# tactic/ - L2 backward-translation layer.
#
# Total order: kernel < conv < macro < tactic < method. The tactic
# layer is the backward-reasoning translator: it reads a goal and
# translates the goal shape into a macro name plus arguments (and
# explicit subgoals). It contains no derivation logic and no
# THEN/ORELSE/REPEAT combinators.
#
#   goal.py   the single definition point of Goal in the system
#             (where open-goal statements are created)
#   steps.py  Tactic base class + rule/cases/intro/induct/rewrite/...
#             each tactic = shape analysis + macro name + arguments
#
# Consumers (method/, theories/<domain>/tactic, imperative/) get
# tactic classes through `from tactic import steps as tactic`; Goal
# comes from `from tactic.goal import Goal`.