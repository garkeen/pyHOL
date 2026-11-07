"""`size_change`: an explicit opt-in to the measure/size termination search.

The recursive call is two constructors down, so the structural check alone
would reject it; the measure search proves `n < Suc (Suc n)` and the
generated equations/induction rule replay.
"""

import unittest

from core import basic
from core import fungen
from core import items
from syntax import pyhol
import method.stable_state as stable


class SizeChangeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        basic.load_metadata()
        basic.load_theory('wfrec_example')

    def test_size_change_replays(self):
        basic.load_theory('wfrec_example')
        content = basic.theory_cache['wfrec_example']['content']
        names = [item.name for item in content
                 if item.name.startswith('sc_drop') and item.ty == 'thm']
        self.assertEqual(len(names), 8)
        for name in names:
            item = next(item for item in content if item.name == name)
            state = stable.StableProofState.create(
                item.prop, dict(item.vars) if item.vars else {})
            for step in item.steps:
                self.assertTrue(state.apply_method_dict(step),
                                '%s: %s' % (name, step))
            self.assertEqual(state.num_gaps, 0)

    def test_size_change_rejects_explicit_measure(self):
        basic.load_theory('nat')
        item = items.parse_item({
            'name': 'sc_bad', 'type': 'nat => nat',
            'size_change': [''],
            'measure': ['"%n. n"'],
            'rules': [
                {'prop': 'sc_bad 0 = 0'},
                {'prop': 'sc_bad (Suc n) = sc_bad n'},
            ],
            'ty': 'def.ind',
        })
        self.assertIsNotNone(item.error)
        self.assertIn('cannot be combined', str(item.error))

    def test_parser_roundtrip(self):
        src = ("theory t\nimports\n\n"
               "fun sc_rt :: nat => nat\n"
               "  size_change\n"
               "  | sc_rt 0 = 0\n"
               "  | sc_rt (Suc (Suc n)) = sc_rt n\n")
        data = pyhol.parse_pyhol(src)
        item = data['content'][0]
        self.assertEqual(item['size_change'], [''])
        text = pyhol.export_pyhol(data)
        self.assertIn('  size_change', text)
        again = pyhol.parse_pyhol(text)['content'][0]
        self.assertEqual(again['size_change'], [''])

    def test_item_layer_treats_size_change_as_termination(self):
        basic.load_theory('nat')
        data = {
            'name': 'sc_item', 'type': 'nat => nat',
            'size_change': [''],
            'rules': [
                {'prop': 'sc_item 0 = 0'},
                {'prop': 'sc_item (Suc (Suc n)) = sc_item n'},
            ],
            'ty': 'def.ind',
        }
        item = items.parse_item(data)
        self.assertIsNone(item.error)
        self.assertTrue(item.size_change)
        self.assertEqual(item.export_json().get('size_change'), [''])
        # The same call without the termination clause is not structural.
        data.pop('size_change')
        data['name'] = 'sc_item_struct'
        data['rules'] = [
            {'prop': 'sc_item_struct 0 = 0'},
            {'prop': 'sc_item_struct (Suc (Suc n)) = sc_item_struct n'},
        ]
        structural = items.parse_item(data)
        self.assertIsNotNone(structural.error)
        self.assertIn('not on a subterm', str(structural.error))

    def test_parse_edit_keeps_size_change(self):
        basic.load_theory('nat')
        item = items.parse_edit({
            'ty': 'def.ind', 'name': 'sc_edit', 'type': 'nat => nat',
            'size_change': True,
            'rules': 'sc_edit 0 = 0\nsc_edit (Suc n) = sc_edit n',
        })
        self.assertIsNone(item.error)
        self.assertTrue(item.size_change)
        self.assertEqual(item.export_json().get('size_change'), [''])

    def test_mutual_size_change_is_rejected(self):
        basic.load_theory('mutual_examples')
        data = {'ty': 'def.ind', 'groups': [
            {'name': 'ma_sz', 'type': 'nat => nat', 'size_change': [''],
             'rules': [
                 {'prop': 'ma_sz 0 = 0'},
                 {'prop': 'ma_sz (Suc n) = mb_sz n'},
             ]},
            {'name': 'mb_sz', 'type': 'nat => nat',
             'rules': [
                 {'prop': 'mb_sz 0 = 1'},
                 {'prop': 'mb_sz (Suc n) = ma_sz n'},
             ]},
        ]}
        errors = {}
        self.assertIsNone(fungen.expand_item(data, errors=errors))
        self.assertIn('size_change', errors['ma_sz and mb_sz'])
        self.assertIn('mutual block', errors['ma_sz and mb_sz'])
