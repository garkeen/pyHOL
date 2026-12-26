"""Unit test for items module."""

import unittest

from kernel import theory
from core import basic
from core import items
from syntax import parser
from syntax import printer
from syntax.settings import global_setting


class ItemsTest(unittest.TestCase):
    def testDatatypeNat(self):
        basic.load_theory('logic_base')
        nat_item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": [], "name": "zero", "type": "nat"},
                {"args": ["n"], "name": "Suc", "type": "nat => nat"}
            ],
            "name": "nat",
            "ty": "type.ind"
        })
        self.assertIsNone(nat_item.error)
        ext = nat_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type nat 0",
            "Constant zero :: nat",
            "Constant Suc :: nat => nat",
            "Theorem nat_zero_Suc_neq: ~(0 = Suc n)",
            "Theorem nat_Suc_inject: Suc n = Suc n1 --> n = n1",
            "Theorem nat_induct: P 0 --> (!n. P n --> P (Suc n)) --> P x",
            "Attribute nat_induct [var_induct]",
            "Theorem nat_cases: P 0 --> (!n. P (Suc n)) --> P x"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testDatatypeList(self):
        basic.load_theory('logic_base')
        list_item = items.parse_item({
            "args": ["a"],
            "constrs": [
                {"args": [], "name": "nil", "type": "'a list"},
                {"args": ["x", "xs"], "name": "cons", "type": "'a => 'a list => 'a list"}
            ],
            "name": "list",
            "ty": "type.ind"
        })
        self.assertIsNone(list_item.error)
        ext = list_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type list 1",
            "Constant nil :: 'a list",
            "Constant cons :: 'a => 'a list => 'a list",
            "Theorem list_nil_cons_neq: ~([] = x # xs)",
            "Theorem list_cons_inject: x # xs = x1 # xs1 --> x = x1 & xs = xs1",
            "Theorem list_induct: P [] --> (!x1. !xs. P xs --> P (x1 # xs)) --> P x",
            "Attribute list_induct [var_induct]",
            "Theorem list_cases: P [] --> (!x1. !xs. P (x1 # xs)) --> P x"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testDatatypeProd(self):
        basic.load_theory('logic_base')
        prod_item = items.parse_item({
            "args": ["a", "b"],
            "constrs": [
                {"args": ["a", "b"], "name": "Pair", "type": "'a => 'b => ('a, 'b) prod"}
            ],
            "name": "prod",
            "ty": "type.ind"
        })
        self.assertIsNone(prod_item.error)
        ext = prod_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type prod 2",
            "Constant Pair :: 'a => 'b => ('a, 'b) prod",
            "Theorem prod_Pair_inject: Pair a b = Pair a1 b1 --> a = a1 & b = b1",
            "Theorem prod_induct: (!a. !b. P (Pair a b)) --> P x",
            "Attribute prod_induct [var_induct]",
            "Theorem prod_cases: (!a. !b. P (Pair a b)) --> P x"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testFunPlus(self):
        basic.load_theory('nat', limit=('def', 'one'))
        plus_item = items.parse_item({
            "name": "plus",
            "rules": [
                {"prop": "0 + n = n"},
                {"prop": "Suc m + n = Suc (m + n)"}
            ],
            "ty": "def.ind",
            "type": "nat ⇒ nat ⇒ nat"
        })
        self.assertIsNone(plus_item.error)
        ext = plus_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Constant plus :: nat => nat => nat",
            "Theorem plus_def_1: 0 + n = n",
            "Attribute plus_def_1 [hint_rewrite]",
            "Theorem plus_def_2: Suc m + n = Suc (m + n)",
            "Attribute plus_def_2 [hint_rewrite]"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testPredEven(self):
        basic.load_theory('nat', limit=('def', 'one'))
        even_item = items.parse_item({
            "name": "even",
            "rules": [
                {"name": "even_zero", "prop": "even 0"},
                {"name": "even_Suc", "prop": "even n --> even (Suc (Suc n))"}
            ],
            "ty": "def.pred",
            "type": "nat => bool"
        })
        self.assertIsNone(even_item.error)
        ext = even_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Constant even :: nat => bool",
            "Theorem even_zero: even 0",
            "Attribute even_zero [hint_backward]",
            "Theorem even_Suc: even n --> even (Suc (Suc n))",
            "Attribute even_Suc [hint_backward]",
            "Theorem even_cases: even _a1 --> (_a1 = 0 --> P) --> (!n. _a1 = Suc (Suc n) --> even n --> P) --> P",
            "Theorem even_induct: P 0 --> (!n. even n --> P n --> P (Suc (Suc n))) --> (!_a1. even _a1 --> P _a1)",
            "Attribute even_induct [var_induct]"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))


    def testQuotient(self):
        basic.load_theory('logic_base')
        nat_item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": [], "name": "zero", "type": "nat"},
                {"args": ["n"], "name": "Suc", "type": "nat => nat"}
            ],
            "name": "nat",
            "ty": "type.ind"
        })
        theory.thy.unchecked_extend(nat_item.get_extension())
        rel_item = items.parse_item({
            "name": "myrel", "type": "nat => nat => bool", "ty": "def.ax"})
        theory.thy.unchecked_extend(rel_item.get_extension())

        quot_item = items.parse_item({
            "name": "myq", "abs": "mk_myq", "rep": "dest_myq",
            "rel": "myrel", "ty": "type.quot"})
        self.assertIsNone(quot_item.error)
        self.assertEqual(quot_item.args, [])
        ext = quot_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type myq 0",
            "Constant mk_myq :: (nat => bool) => myq",
            "Constant dest_myq :: myq => nat => bool",
            "Theorem myq_abs_rep: !a. mk_myq (dest_myq a) = a",
            "Theorem myq_rep_abs: !s. (?x. s = myrel x) <--> dest_myq (mk_myq s) = s"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testQuotientDomain(self):
        basic.load_theory('logic_base')
        nat_item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": [], "name": "zero", "type": "nat"},
                {"args": ["n"], "name": "Suc", "type": "nat => nat"}
            ],
            "name": "nat",
            "ty": "type.ind"
        })
        theory.thy.unchecked_extend(nat_item.get_extension())
        rel_item = items.parse_item({
            "name": "myrel_d", "type": "nat => nat => bool", "ty": "def.ax"})
        theory.thy.unchecked_extend(rel_item.get_extension())
        dom_item = items.parse_item({
            "name": "dom_d", "type": "nat => bool", "ty": "def.ax"})
        theory.thy.unchecked_extend(dom_item.get_extension())

        quot_item = items.parse_item({
            "name": "myqd", "abs": "mk_myqd", "rep": "dest_myqd",
            "rel": "myrel_d", "domain": "dom_d", "ty": "type.quot"})
        self.assertIsNone(quot_item.error)
        self.assertEqual(quot_item.args, [])
        ext = quot_item.get_extension()
        theory.thy.unchecked_extend(ext)
        ext_output = [
            "Type myqd 0",
            "Constant mk_myqd :: (nat => bool) => myqd",
            "Constant dest_myqd :: myqd => nat => bool",
            "Theorem myqd_abs_rep: !a. mk_myqd (dest_myqd a) = a",
            "Theorem myqd_rep_abs: !s. (?x. dom_d x & s = myrel_d x) <--> dest_myqd (mk_myqd s) = s"
        ]

        with global_setting(unicode=False):
            self.assertEqual(printer.print_extensions(ext), '\n'.join(ext_output))

    def testQuotientBadDomain(self):
        basic.load_theory('logic_base')
        nat_item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": [], "name": "zero", "type": "nat"},
                {"args": ["n"], "name": "Suc", "type": "nat => nat"}
            ],
            "name": "nat",
            "ty": "type.ind"
        })
        theory.thy.unchecked_extend(nat_item.get_extension())
        rel_item = items.parse_item({
            "name": "myrel_bd", "type": "nat => nat => bool", "ty": "def.ax"})
        theory.thy.unchecked_extend(rel_item.get_extension())
        # Not a predicate: nat => nat, not nat => bool.
        bad_dom = items.parse_item({
            "name": "baddom", "type": "nat => nat", "ty": "def.ax"})
        theory.thy.unchecked_extend(bad_dom.get_extension())

        bad_item = items.parse_item({
            "name": "badqd", "abs": "mk_badqd", "rep": "dest_badqd",
            "rel": "myrel_bd", "domain": "baddom", "ty": "type.quot"})
        self.assertIsNotNone(bad_item.error)
        self.assertIn("domain must have type", str(bad_item.error))

    def testQuotientBadRelation(self):
        basic.load_theory('logic_base')
        nat_item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": [], "name": "zero", "type": "nat"},
                {"args": ["n"], "name": "Suc", "type": "nat => nat"}
            ],
            "name": "nat",
            "ty": "type.ind"
        })
        theory.thy.unchecked_extend(nat_item.get_extension())
        # Not a relation: nat => nat, not nat => nat => bool.
        bad_rel = items.parse_item({
            "name": "badrel", "type": "nat => nat", "ty": "def.ax"})
        theory.thy.unchecked_extend(bad_rel.get_extension())

        bad_item = items.parse_item({
            "name": "badq", "abs": "mk_bad", "rep": "dest_bad",
            "rel": "badrel", "ty": "type.quot"})
        self.assertIsNotNone(bad_item.error)
        self.assertIn("A => A => bool", str(bad_item.error))


    def testTypeAbbrev(self):
        basic.load_theory('logic_base')
        ab_item = items.parse_item({
            "name": "set", "args": ["a"], "def": "'a => bool",
            "ty": "type.abbrev"})
        self.assertIsNone(ab_item.error)
        self.assertEqual(ab_item.defn, parser.parse_type("'a => bool"))
        # No theory extension: abbreviations are parser state only, so
        # no type constant and no axiom enters the theory.
        self.assertEqual(ab_item.get_extension(), [])
        # Uses are expanded away, in postfix type syntax.
        self.assertEqual(parser.parse_type("bool set"),
                         parser.parse_type("bool => bool"))

    def testTypeAbbrevBadVar(self):
        basic.load_theory('logic_base')
        bad_item = items.parse_item({
            "name": "foo", "args": ["a"], "def": "'a => 'b",
            "ty": "type.abbrev"})
        self.assertIsNotNone(bad_item.error)
        self.assertIn("not parameters", str(bad_item.error))


class StructRecursionTest(unittest.TestCase):
    """The structural-recursion check for fun (def.ind) definitions."""

    def testFunRecurseParamTransform(self):
        # EL-style: recursion on nat, the list parameter is transformed
        # by rev in the recursive call.  This must pass.
        basic.load_theory('list')
        item = items.parse_item({
            "name": "el",
            "rules": [
                {"prop": "el 0 l = l"},
                {"prop": "el (Suc n) l = el n (rev l)"}
            ],
            "ty": "def.ind",
            "type": "nat => 'a list => 'a list"
        })
        self.assertIsNone(item.error)

    def testFunMultiPatterns(self):
        # Constructor patterns on two arguments are structural when the
        # recursive call decreases at the first one; `nth` is the sample.
        basic.load_theory('list')
        item = items.parse_item({
            "name": "nth",
            "rules": [
                {"prop": "nth (x # xs) 0 = x"},
                {"prop": "nth (x # xs) (Suc n) = nth xs n"}
            ],
            "ty": "def.ind",
            "type": "'a list => nat => 'a"
        })
        self.assertIsNone(item.error)

    def testFunBadNotSubterm(self):
        # A recursive call on the whole pattern (Suc n) rather than a
        # subterm (n) must be rejected.
        basic.load_theory('nat', limit=('def', 'one'))
        item = items.parse_item({
            "name": "bad",
            "rules": [
                {"prop": "bad 0 = 0"},
                {"prop": "bad (Suc n) = bad (Suc n)"}
            ],
            "ty": "def.ind",
            "type": "nat => nat"
        })
        self.assertIsNotNone(item.error)
        self.assertIn('not on a subterm', str(item.error))

    def testFunBadNoPattern(self):
        # Recursive calls with no constructor pattern at all must be
        # rejected.
        basic.load_theory('nat', limit=('def', 'one'))
        item = items.parse_item({
            "name": "bad",
            "rules": [
                {"prop": "bad n = bad n"}
            ],
            "ty": "def.ind",
            "type": "nat => nat"
        })
        self.assertIsNotNone(item.error)
        self.assertIn('without any constructor pattern', str(item.error))

    def testFunBadDuplicate(self):
        # Two equations for the same constructor must be rejected.
        basic.load_theory('nat', limit=('def', 'one'))
        item = items.parse_item({
            "name": "bad",
            "rules": [
                {"prop": "bad 0 = 0"},
                {"prop": "bad 0 = 1"}
            ],
            "ty": "def.ind",
            "type": "nat => nat"
        })
        self.assertIsNotNone(item.error)
        self.assertIn('duplicate equations', str(item.error))

    def testFunBadParamNotVar(self):
        # A non-recursion argument with a non-variable pattern must be
        # rejected.
        # A plain theorem: the `fun` items around it are expanded by
        # the generator whenever the method layer is loaded, so a
        # limit naming one of them would depend on that.
        basic.load_theory('nat', limit=('thm', 'add_0_right'))
        item = items.parse_item({
            "name": "bad",
            "rules": [
                {"prop": "bad 0 (m + 1) = 0"},
                {"prop": "bad (Suc n) m = n"}
            ],
            "ty": "def.ind",
            "type": "nat => nat => nat"
        })
        self.assertIsNotNone(item.error)
        self.assertIn('must be plain variables', str(item.error))

    def testDatatypeBadNegative(self):
        # A constructor whose argument has the datatype in a function
        # domain (negative occurrence) must be rejected.
        basic.load_theory('logic_base')
        item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": ["f"], "name": "B", "type": "(bad => bad) => bad"}
            ],
            "name": "bad",
            "ty": "type.ind"
        })
        self.assertIsNotNone(item.error)
        self.assertIn('negative occurrence', str(item.error))

    def testDatatypeBadNested(self):
        # An occurrence of the datatype inside another datatype (here
        # 'bad list') is not supported and must be rejected.
        basic.load_theory('list')
        item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": ["l"], "name": "B", "type": "bad list => bad"}
            ],
            "name": "bad",
            "ty": "type.ind"
        })
        self.assertIsNotNone(item.error)
        self.assertIn('not supported', str(item.error))

    def testDatatypePositive(self):
        # The datatype in the range of a function argument is a
        # strictly positive occurrence and must be accepted.
        basic.load_theory('nat', limit=('def', 'one'))
        item = items.parse_item({
            "args": [],
            "constrs": [
                {"args": ["f"], "name": "B", "type": "(nat => bad) => bad"}
            ],
            "name": "bad",
            "ty": "type.ind"
        })
        self.assertIsNone(item.error)


class MutualFunTest(unittest.TestCase):
    """`fun ... and ...`: one item for the group, and no axioms of its own.

    The block is parsed -- and its equations are read with every function
    of the group in scope, which is what a call across the group needs --
    or it reports itself and registers nothing, least of all axioms,
    which no structural check could make consistent for a call that
    crosses functions.

    What *emits* a block is the loader, through the sum encoding
    (`fungen._expand_mutual`); the item below is what a block becomes when
    that encoding does not apply (the sum datatype out of scope, a group
    whose clauses put it out of reach), and the tests here are about the
    item's own contract: the group's names are in scope while it is read,
    the equations belong to their function, and `get_extension` refuses.
    """

    def _block(self, groups=None):
        return items.parse_item({
            "ty": "def.ind",
            "groups": groups or [
                {"name": "even2", "type": "nat => bool",
                 "rules": [{"prop": "even2 0 = true"},
                           {"prop": "even2 (Suc n) = odd2 n"}]},
                {"name": "odd2", "type": "nat => bool",
                 "rules": [{"prop": "odd2 0 = false"},
                           {"prop": "odd2 (Suc n) = even2 n"}]},
            ]})

    def testGroupIsOneItemAndReportsTheGap(self):
        basic.load_theory('nat', limit=('def', 'one'))
        item = self._block()
        self.assertIsNotNone(item.error)
        self.assertIn('sum encoding', str(item.error))
        self.assertEqual(item.name, 'even2 and odd2')
        self.assertEqual([g['name'] for g in item.groups], ['even2', 'odd2'])
        self.assertEqual(len(item.parsed_groups), 2)

    def testGroupRegistersNothing(self):
        # No constant and no equation theorem: the block has neither.
        basic.load_theory('nat', limit=('def', 'one'))
        self._block()
        with self.assertRaises(theory.TheoryException):
            theory.get_theorem('even2_def_1')
        with self.assertRaises(theory.TheoryException):
            theory.get_theorem('odd2_def_2')

    def testGroupRefusesAxioms(self):
        basic.load_theory('nat', limit=('def', 'one'))
        item = self._block()
        with self.assertRaises(items.ItemException) as ctx:
            item.get_extension()
        self.assertIn('emitted, not axiomatized', str(ctx.exception))

    def testGroupRulesBelongToTheirFunction(self):
        # Equations are still each function's own: the head of a rule's
        # left hand side is the function it defines.  (Reading the
        # *right* hand side is where the sibling comes in.)
        basic.load_theory('nat', limit=('def', 'one'))
        item = self._block(groups=[
            {"name": "even3", "type": "nat => bool",
             "rules": [{"prop": "odd3 0 = true"}]},
            {"name": "odd3", "type": "nat => bool",
             "rules": [{"prop": "odd3 (Suc n) = even3 n"}]}])
        self.assertIsNotNone(item.error)
        self.assertIn('wrong head of lhs', str(item.error))

    def testGroupTakesMeasuresAndARelation(self):
        # A mutual block's descent is one chain per function (`measure`,
        # read by `fungen._block_order`) or a relation of the group's own
        # over the sum it is encoded in, with the `wf`/`descent` lemmas a
        # single function's relation takes.  The item reads either set of
        # clauses and leaves them to the emitter; what it reports here is
        # only that the encoding is out of reach (this file has `nat`, not
        # the sum datatype).
        basic.load_theory('nat', limit=('def', 'one'))
        item = self._block(groups=[
            {"name": "even4", "type": "nat => bool",
             "measure": ['"%n. n"'],
             "rules": [{"prop": "even4 (Suc n) = even4 n"}]}])
        self.assertIsNotNone(item.error)
        self.assertIn('sum encoding', str(item.error))

        basic.load_theory('nat', limit=('def', 'one'))
        item = self._block(groups=[
            {"name": "even5", "type": "nat => bool",
             "relation": ['"%p q. p < q"'],
             "wf": ['"even5_lt_wf"'],
             "descent": ['"even5_dec"'],
             "rules": [{"prop": "even5 (Suc n) = even5 n"}]}])
        self.assertIsNotNone(item.error)
        self.assertIn('sum encoding', str(item.error))

    def testSingleFunctionKeepsTheFlatShape(self):
        # The one-function case is untouched: same data keys, same
        # attributes, no `groups`.
        basic.load_theory('nat', limit=('def', 'one'))
        item = items.parse_item({
            "name": "f2", "type": "nat => nat",
            "rules": [{"prop": "f2 0 = 0"}], "ty": "def.ind"})
        self.assertIsNone(item.error)
        self.assertIsNone(item.groups)
        self.assertEqual(item.name, 'f2')


class DatatypeFamilyTest(unittest.TestCase):
    """`datatype ... and ...`: the members are declared together.

    The item registers every member and states its axioms with the whole
    family in scope -- the induction rules are mutual, one predicate per
    member -- and refuses a family whose members do not fit together
    (different type arguments, a negative occurrence).

    The family's *subterm relation* and *size* are not generated: a
    descent that crosses the family is not structural on one member, and
    the relation that covers it is the family's own, over the sum of its
    members.  The tests here pin that
    boundary as well: a `fun` recursing over a family keeps its axioms.
    """

    def _family(self, groups=None):
        return items.parse_item({'ty': 'type.ind', 'groups': groups or [
            {'name': 'tree7', 'args': [], 'constrs': [
                {'name': 'Lf7', 'args': [], 'type': 'tree7'},
                {'name': 'Nd7', 'args': ['l', 'f'],
                 'type': 'tree7 ⇒ fr7 ⇒ tree7'}]},
            {'name': 'fr7', 'args': [], 'constrs': [
                {'name': 'Em7', 'args': [], 'type': 'fr7'},
                {'name': 'Cn7', 'args': ['t', 'f'],
                 'type': 'tree7 ⇒ fr7 ⇒ fr7'}]}]})

    def testTheInductionRulesAreMutual(self):
        """One predicate per member, in the family's order.

        `tree7_induct` is about the trees, but its premises are the whole
        family's -- the branch for `Nd7 l f` assumes `P2 f`, the statement
        about the *forests* -- which is what makes the rule strong enough
        for a family.  The rule of the other member is the same statement
        with the other conclusion, so a proof can start from either.
        """
        basic.load_theory('nat')
        item = self._family()
        self.assertIsNone(item.error)
        self.assertEqual(item.name, 'tree7 and fr7')
        theory.thy.unchecked_extend(item.get_extension())
        tree = str(theory.get_theorem('tree7_induct').prop)
        forest = str(theory.get_theorem('fr7_induct').prop)
        self.assertIn('P1 Lf7', tree)
        self.assertIn('P1 l', tree)
        self.assertIn('P2 f', tree)
        self.assertIn('P1 (Nd7 l f)', tree)
        self.assertTrue(tree.endswith('P1 ?x'), tree)
        self.assertTrue(forest.endswith('P2 ?x'), forest)
        self.assertIn('P2 (Cn7 t f)', forest)
        # The per-member rules are the ones a single datatype gets.
        self.assertIn('P1 (Nd7 l f)', str(theory.get_theorem('tree7_cases').prop))
        self.assertIn('P2 (Cn7 t f)', str(theory.get_theorem('fr7_cases').prop))
        self.assertIsNotNone(theory.get_theorem('tree7_Lf7_Nd7_neq'))
        self.assertIsNotNone(theory.get_theorem('fr7_Cn7_inject'))

    def testAMemberAtOtherTypeArgumentsIsRefused(self):
        """One predicate per member serves every rule.

        A member declared at other type arguments than its siblings could
        not be covered by them, so the family is refused instead of being
        given a rule that cannot state it.
        """
        basic.load_theory('nat')
        item = self._family(groups=[
            {'name': 'pa7', 'args': ['a'], 'constrs': [
                {'name': 'Pa7', 'args': [], 'type': "'a pa7"}]},
            {'name': 'pb7', 'args': ['a', 'b'], 'constrs': [
                {'name': 'Pb7', 'args': [], 'type': "('a, 'b) pb7"}]}])
        self.assertIsNotNone(item.error)
        self.assertIn('same type arguments', str(item.error))

    def testANegativeOccurrenceIsRefused(self):
        basic.load_theory('nat')
        item = self._family(groups=[
            {'name': 'na7', 'args': [], 'constrs': [
                {'name': 'Na7', 'args': ['f'], 'type': '(na7 ⇒ nat) ⇒ na7'}]},
            {'name': 'nb7', 'args': [], 'constrs': [
                {'name': 'Nb7', 'args': [], 'type': 'nb7'}]}])
        self.assertIsNotNone(item.error)
        self.assertIn('negative occurrence', str(item.error))

    def testAFamilyGetsNoSubtermRelationAndNoSize(self):
        """The boundary, pinned: what is not generated is not generated.

        A family's subterm relation would be the family's own (a
        `tree7`-subterm of an `fr7` term is a subterm too), and its size
        would be mutual -- both belong to the family rather than to one
        member, and neither is ported yet.  What a member does get is its
        destructors, which is what pattern matching needs.
        """
        from core import datgen
        basic.load_theory('nat')
        data = {'ty': 'type.ind', 'groups': [
            {'name': 'tree7', 'args': [], 'constrs': [
                {'name': 'Lf7', 'args': [], 'type': 'tree7'},
                {'name': 'Nd7', 'args': ['l', 'f'],
                 'type': 'tree7 ⇒ fr7 ⇒ tree7'}]},
            {'name': 'fr7', 'args': [], 'constrs': [
                {'name': 'Em7', 'args': [], 'type': 'fr7'},
                {'name': 'Cn7', 'args': ['t', 'f'],
                 'type': 'tree7 ⇒ fr7 ⇒ fr7'}]}]}
        # The loader registers the block first (`basic._load_group`), and
        # what is generated is read against that state.
        item = items.parse_item(data)
        theory.thy.unchecked_extend(item.get_extension())
        self.assertIsNone(datgen.expand_size(data))
        names = [e['name'] for e in datgen.expand_item(data, [])]
        self.assertEqual(names, ['tree7_Nd7_1', 'tree7_Nd7_1_rule',
                                 'tree7_Nd7_2', 'tree7_Nd7_2_rule',
                                 'fr7_Cn7_1', 'fr7_Cn7_1_rule',
                                 'fr7_Cn7_2', 'fr7_Cn7_2_rule'])
        self.assertNotIn('tree7_wf_subterm', names)

    def testItemSchemaCoversAllItemTypes(self):
        schema = items.get_item_schema()
        spec_tys = [spec['ty'] for spec in schema['items']]
        self.assertEqual(set(spec_tys), set(items.item_table.keys()))
        self.assertIn('var_induct', [a['name'] for a in schema['attributes']])
        self.assertEqual(
            schema['fun_clauses'],
            ['measure', 'relation', 'wf', 'descent', 'size_change'])
        for spec in schema['items']:
            self.assertIn('label', spec)
            self.assertIn('keyword', spec)
            self.assertIn('defaults', spec)

    def testAxTypeNameArgsAndMissingError(self):
        basic.load_theory('logic_base')
        ok_item = items.parse_edit({
            'ty': 'type.ax', 'name': 'pair_ax', 'args': ['a', 'b'],
        })
        self.assertIsNone(ok_item.error)
        self.assertEqual(ok_item.get_display()['name'], 'pair_ax')
        self.assertEqual(ok_item.get_display()['args'], ['a', 'b'])
        self.assertEqual(ok_item.export_json()['args'], ['a', 'b'])

        bad_item = items.parse_edit({'ty': 'type.ax', 'name': '', 'args': []})
        self.assertIsNotNone(bad_item.error)
        self.assertEqual(bad_item.export_json()['ty'], 'type.ax')

    def testDatatypeStringConstrsAndThreeMemberFamily(self):
        basic.load_theory('nat')
        box = items.parse_edit({
            'ty': 'type.ind',
            'name': 'box8',
            'args': ['a'],
            'constrs': "MkBox8 (x :: 'a) :: 'a box8",
        })
        self.assertIsNone(box.error)
        self.assertEqual(box.args, ['a'])
        self.assertEqual(len(box.constrs), 1)
        self.assertEqual(box.constrs[0]['name'], 'MkBox8')

        # N-member mutual family (N = 3) must preserve all groups on export.
        data = {
            'ty': 'type.ind',
            'groups': [
                {'name': 't8a', 'args': [], 'constrs': [
                    {'name': 'Leaf8', 'args': [], 'type': 't8a'},
                    {'name': 'Node8a', 'args': ['x', 'y'], 'type': 't8b => t8c => t8a'}]},
                {'name': 't8b', 'args': [], 'constrs': [
                    {'name': 'Mk8b', 'args': ['x'], 'type': 't8a => t8b'}]},
                {'name': 't8c', 'args': [], 'constrs': [
                    {'name': 'Mk8c', 'args': ['x'], 'type': 't8b => t8c'}]},
            ],
        }
        fam = items.parse_item(data)
        self.assertIsNone(fam.error)
        exported = fam.export_json()
        self.assertEqual([g['name'] for g in exported['groups']],
                         ['t8a', 't8b', 't8c'])
        self.assertEqual([g['name'] for g in fam.get_display()['groups']],
                         ['t8a', 't8b', 't8c'])

        # Invalid empty constructor list fails cleanly without crashing export.
        bad = items.parse_edit({'ty': 'type.ind', 'name': 'empty8', 'args': [], 'constrs': []})
        self.assertIsNotNone(bad.error)
        self.assertEqual(bad.export_json()['ty'], 'type.ind')
        self.assertEqual(bad.get_display()['ty'], 'type.ind')

    def testFunAndInductiveEditClausesAndErrors(self):
        basic.load_theory('nat')
        # Single function with unquoted edit measure and list-form rules.
        f1 = items.parse_edit({
            'ty': 'def.ind',
            'name': 'down8',
            'type': 'nat => nat',
            'measure': '(%n::nat. n)',
            'rules': [{'prop': 'down8 0 = 0'},
                      {'prop': 'down8 (Suc n) = down8 n'}],
        })
        self.assertIsNone(f1.error)
        exp1 = f1.export_json()
        self.assertTrue(exp1['measure'])
        self.assertEqual(len(exp1['rules']), 2)
        web1 = f1.export_web()
        self.assertIn('measure', web1['display'])

        # Multi-function group (2 members) with size_change boolean.
        mf = items.parse_edit({
            'ty': 'def.ind',
            'groups': [
                {'name': 'ev8', 'type': 'nat => bool',
                 'size_change': True,
                 'rules': ['ev8 0 = true', 'ev8 (Suc n) = od8 n']},
                {'name': 'od8', 'type': 'nat => bool',
                 'size_change': True,
                 'rules': ['od8 0 = false', 'od8 (Suc n) = ev8 n']},
            ],
        })
        self.assertIsNotNone(mf.error)  # Fun._parse_groups defers to fungen
        self.assertTrue(hasattr(mf, 'parsed_groups'))
        exp_mf = mf.export_json()
        self.assertEqual([g['name'] for g in exp_mf['groups']], ['ev8', 'od8'])
        self.assertTrue(exp_mf['groups'][0]['size_change'])
        web_mf = mf.export_web()
        self.assertEqual(len(web_mf['edit']['groups']), 2)

        # Invalid fun rule fails cleanly and export_web works with highlight=False.
        bad_fun = items.parse_edit({
            'ty': 'def.ind', 'name': 'badf8', 'type': 'nat => nat',
            'rules': ['badf8 n = Suc (badf8 n)'],
        })
        self.assertIsNotNone(bad_fun.error)
        web_bad = bad_fun.export_web()
        self.assertIn('error', web_bad)
        self.assertIsInstance(web_bad['edit']['rules'], str)

        # Inductive predicate supports both string and list rules, rejects invalid.
        ind_ok = items.parse_edit({
            'ty': 'def.pred', 'name': 'is_z8', 'type': 'nat => bool',
            'rules': ['is_z8_0: is_z8 0'],
        })
        self.assertIsNone(ind_ok.error)
        theory.thy.unchecked_extend(ind_ok.get_extension())
        self.assertEqual(ind_ok.export_json()['rules'],
                         [{'name': 'is_z8_0', 'prop': 'is_z8 0'}])

        ind_bad = items.parse_edit({
            'ty': 'def.pred', 'name': 'bad_ind8', 'type': 'nat => bool',
            'rules': 'missing_colon_rule',
        })
        self.assertIsNotNone(ind_bad.error)
        self.assertIn('error', ind_bad.export_web())

    def testQuotientDomainAndPostParseErrorExport(self):
        basic.load_theory('logic_base')
        q = items.parse_item({
            'ty': 'type.quot', 'name': 'qdom8', 'abs': 'abs8', 'rep': 'rep8',
            'rel': "(equals :: 'a => 'a => bool)", 'domain': '  ',
        })
        self.assertIsNone(q.error)
        self.assertNotIn('domain', q.export_json())

        # Post-parse extension errors leave parsed Type/Term objects in fields;
        # display, export_json, and export_web must still serialize cleanly.
        c = items.parse_item({'ty': 'def.ax', 'name': 'k8', 'type': 'bool', 'overloaded': True})
        d = items.parse_item({'ty': 'def', 'name': 'd8', 'type': 'bool', 'prop': 'd8 = true'})
        t = items.parse_item({'ty': 'thm', 'name': 't8', 'vars': {'A': 'bool'}, 'prop': 'A --> A', 'steps': []})
        ab = items.parse_item({'ty': 'type.abbrev', 'name': 'ab8', 'args': ['a'], 'def': "'a => bool"})
        for it in (q, c, d, t, ab):
            self.assertIsNone(it.error)
            it.error = items.ItemException('simulated duplicate')
            it.trace = ''
            self.assertIn('ty', it.export_json())
            self.assertIn('ty', it.get_display())
            self.assertIn('error', it.export_web())
        self.assertTrue(c.export_json().get('overloaded'))


if __name__ == "__main__":
    unittest.main()
