# Tests for the D5 / A5 / A6 declaration batch: the new theory families and
# the auto2 program-verification declarations load, and their key constants
# are registered.

import unittest

from core import basic
from kernel import theory


D5 = [
    ('lattice', 'is_complete_lattice'),
    ('closure', 'rtrancl'),
    ('finset', 'fset_card'),
    ('vector', 'vec_append'),
    ('tree', 'tree_map'),
    ('record', 'record_get1'),
    ('binomial', 'binomial'),
    ('algebra', 'is_field'),
    ('algebra', 'is_euclidean_domain'),
    ('filter', 'is_filter'),
    ('cardinal', 'card_eq'),
    ('topology', 'closure'),
    ('string', 'str_append'),
    ('interval_sum', 'sum_between'),
    ('rat', 'rat_inverse'),
]

A5 = [
    ('mapping_str', 'meval'),
    ('mapping_str', 'map_of_aset'),
    ('union_find', 'ufa_alpha'),
    ('interval', 'is_overlap'),
    ('arrays_ex', 'rev_swap'),
    ('indexed_pqueue', 'is_heap'),
    ('bst', 'tree_insert'),
    ('rbtree', 'rbt_insert'),
    ('quicksort', 'quicksort'),
    ('interval_tree', 'it_insert'),
    ('rect_intersect', 'rect_inter'),
    ('connectivity', 'connected_rel'),
    ('dijkstra', 'dist'),
]

A6 = [
    ('heap', 'bind'),
    ('sep_logic', 'hoare_triple'),
    ('sep_auto', 'assert_cmd'),
    ('arrays_impl', 'array_copy_imp'),
    ('dynamic_array', 'dyn_array'),
    ('linked_list', 'os_list'),
    ('linked_list', 'os_insert_sort_aux'),
    ('linked_list', 'merge_os_list'),
    ('bst_impl', 'btree'),
    ('bst_impl', 'bst_node_encode'),
    ('rbtree_impl', 'rbtree'),
    ('rbtree_impl', 'btree_rotate_l'),
    ('rbtree_impl', 'rbt_delete'),
    ('interval_tree_impl', 'int_tree'),
    ('interval_tree_impl', 'delete_impl'),
    ('indexed_pqueue_impl', 'idx_pqueue'),
    ('indexed_pqueue_impl', 'delete_min_idx_pqueue'),
    ('indexed_pqueue_impl', 'idx_bubble_down'),
    ('union_find_impl', 'is_uf'),
    ('quicksort_impl', 'quicksort_imp'),
    ('connectivity_impl', 'connected_rel_imp'),
    ('dijkstra_impl', 'dstate_assn'),
    ('rect_intersect_impl', 'rect_inter_impl'),
    ('rect_intersect_impl', 'operation_encode'),
    ('gcd_impl', 'gcd_impl'),
]


class D5A5A6Test(unittest.TestCase):

    def testD5Theories(self):
        for name, const in D5:
            basic.load_theory(name)
            theory.thy.get_term_sig(const, stvar=True)

    def testA5Functional(self):
        for name, const in A5:
            basic.load_theory(name)
            theory.thy.get_term_sig(const, stvar=True)

    def testA6Imperative(self):
        basic.load_theory('sep_examples')
        for name, const in A6:
            basic.load_theory(name)
            theory.thy.get_term_sig(const, stvar=True)

    def testA6NoDeclarationErrors(self):
        names = ['sep_logic', 'sep_auto', 'sep_logic_base', 'sep_examples',
                 'arrays_impl', 'dynamic_array', 'linked_list', 'bst_impl',
                 'rbtree_impl', 'interval_tree_impl', 'indexed_pqueue_impl',
                 'union_find_impl', 'quicksort_impl', 'connectivity_impl',
                 'dijkstra_impl', 'rect_intersect_impl', 'gcd_impl']
        for name in names:
            basic.load_theory_cache(name)
            failures = [(item.ty, item.name, item.error)
                        for item in basic.theory_cache[name]['content']
                        if item.error]
            self.assertEqual([], failures, name)

    def testA6ClosureNoDeclarationErrors(self):
        basic.load_theory('sep_examples')
        closure = basic.get_import_order(
            basic.theory_cache['sep_examples']['imports']) + ['sep_examples']
        for name in closure:
            failures = [(item.ty, item.name, item.error)
                        for item in basic.theory_cache[name]['content']
                        if item.error]
            self.assertEqual([], failures, name)

    def testA6ClosurePropsPrintable(self):
        basic.load_theory('sep_examples')
        for name, th in theory.thy.get_data('theorems').items():
            try:
                str(th.prop)
            except Exception as e:
                self.fail('cannot print %s: %s' % (name, e))


if __name__ == '__main__':
    unittest.main()
