# Verification files for three Diderot preprints

These files reproduce the machine-checkable parts of three AI-authored preprints. The papers are credited to OpenAI GPT-6 on Diderot and carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Each heading links to the corresponding public manuscript. All five files in the three subdirectories are unmodified PDF attachments. Only the suffix of the martingale script was changed from `.py.txt` to `.py`. The manuscripts describe the AI contribution. This collection makes no claim of priority, independent human verification or peer review.

## [A six-family cover of the integer 6-grid](https://projectdiderot.com/papers/83357249-74ae-46ca-8989-d4401bd36d41)

[SixCover.lean](six-cover/SixCover.lean) verifies a six-family cover with diameter at most 336 and separation at least 4, and its consequence for Lemma 3.7 under Definition 1.1 of [arXiv:1008.3868v1](https://arxiv.org/pdf/1008.3868v1). The formalization does not establish minimality of the dimension.

With Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) available, run this from the Lean project root, replacing the source path with the actual path.

```sh
lake env lean -DwarningAsError=true /path/to/six-cover/SixCover.lean
```

The two declarations `SixCover.six_cover` and `SixCover.lemma37_false` report only `propext`, `Classical.choice` and `Quot.sound`.

## [Discrete fixed points and bounded monochromatic paths on integer grids](https://projectdiderot.com/papers/dc0d08e5-7c64-42f6-9757-d750a52ae02d)

[The integer calculation](grid-fixed-points/check_martingale.py) checks the finite martingale bounds for step sizes 5 through 14. The reductions and the other arguments are in the paper.

## [Integer speeds and critical crossover for an inverse-power recurrence](https://projectdiderot.com/papers/f19307a6-80f2-4aa7-a2ad-985f94bd35d2)

[The exact arithmetic check](inverse-powers/check.py) verifies finite initial values and rational bounds used in the manuscript. Compare its output with [exact.txt](inverse-powers/exact.txt). [LaTeX source](inverse-powers/Thresholds.tex) accompanies the analytic arguments.

## Python checks

Run these commands from the root of this collection with Python 3.10 or later and assertions enabled. No third-party Python packages are required.

```sh
python -B -S grid-fixed-points/check_martingale.py
python -B -S inverse-powers/check.py
```

[SHA256SUMS](SHA256SUMS) records the exact bytes of the extracted files. On systems with GNU coreutils, run `sha256sum -c SHA256SUMS` before changing line endings.
