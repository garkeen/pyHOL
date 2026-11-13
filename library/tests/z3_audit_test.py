"""Tests for the static z3-step audit.

The scanner is purely textual: it must count explicit `← z3` proof steps and
ignore prose, comments, and identifiers that merely contain `z3`.
"""

import contextlib
import io
import unittest
from pathlib import Path

import z3_audit


LIB = Path(__file__).resolve().parents[1]


class Z3AuditTest(unittest.TestCase):
    def testCountsExplicitStepLines(self):
        text = (
            "proof\n"
            "  ← z3 goal=0\n"
            "  ← z3 goal=3 facts=[1,2]\n"
            "qed\n"
        )
        self.assertEqual(z3_audit.count_z3_steps(text), 2)

    def testIgnoresMentionsAndIdentifiers(self):
        text = (
            "  -- proved by the z3 oracle\n"
            "  _VAR z3\n"
            "  ← intro \"R3, x3, y3, z3\" goal=16\n"
            "  → z3 goal=4\n"
            "  ← z3x goal=0\n"
        )
        self.assertEqual(z3_audit.count_z3_steps(text), 0)

    def testHoareHasTwoSteps(self):
        self.assertEqual(z3_audit.scan_file(LIB / "hoare.pyhol"), 2)

    def testCheckModeFailsWhenStepsRemain(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = z3_audit.main(["--check", "--file", "hoare"])
        self.assertEqual(code, 1)
        self.assertIn("TOTAL: 2", out.getvalue())

    def testCheckModePassesWithoutSteps(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = z3_audit.main(["--check", "--file", "nat"])
        self.assertEqual(code, 0)
        self.assertIn("TOTAL: 0", out.getvalue())


if __name__ == "__main__":
    unittest.main()
