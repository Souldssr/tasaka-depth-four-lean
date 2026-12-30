"""Regression cases for the GitHub math checker. No network required."""
from pathlib import Path
from runpy import run_path
import unittest

formulas = run_path(str(Path(__file__).with_name("check_github_math.py")))["formulas"]


class GitHubMathTests(unittest.TestCase):
    def test_preserves_tex_and_skips_code(self):
        tex = r"\inf_{0\lt x\lt 1} f_{m+k}(x) = \lambda_*"
        text = ("`$run` and $`x_*`$\n\n```math\n" + tex + "\n```\n\n"
                "~~~sh\necho $run\n~~~\n")
        self.assertEqual(list(formulas("a.md", text)), [(1, False, "x_*"), (3, True, tex)])

    def test_rejects_damaged_or_ambiguous_input(self):
        for case in (
            r"$$ \inf\_{0\&lt;x\&lt;1}\lambda\_\_ $$",
            r"$\lambda_*$", r"$`\lambda__`$", r"$`x&lt;1`$", r"$`\mu\_\*`$",
            r"$`0<x<1`$", r"$`f_{k`$", r"```math", r"$`x`", r"\(x\)",
            "```math\nx\\\\\ny\n```", "| $`|x|`$ |",
        ):
            with self.subTest(case=case), self.assertRaisesRegex(ValueError, r"bad.md:\d+"):
                list(formulas("bad.md", case))

    def test_row_break_and_alignment(self):
        tex = r"\begin{aligned}x&=1\\[0pt]" + "\n" + r"y&=2\end{aligned}"
        self.assertEqual(list(formulas("ok.md", "```math\n" + tex + "\n```")), [(1, True, tex)])


if __name__ == "__main__":
    unittest.main()
