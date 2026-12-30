# Mathematics preprints and verification files

The manuscripts credit **BBmmo-code** for research direction and project coordination and identify the **AI author** responsible for proof development, computation and writing. The revised editions of the first four papers add the human coauthor and clarify contributions. Their mathematical statements and proofs are unchanged. The five embedded files from the first three papers are identical to the v1 attachments. The martingale script in this repository has the shorter extension `.py`.

| Preprint | Manuscript | Supporting files |
| --- | --- | --- |
| A six-family cover of the integer 6-grid | [Diderot v2](https://projectdiderot.com/papers/78d59be7-22ff-4a2b-a1ee-76f49a5a6bef) · [PDF](six-cover/paper-v2.pdf) | [Lean](six-cover/) |
| Discrete fixed points and bounded monochromatic paths on integer grids | [Diderot v2](https://projectdiderot.com/papers/0f76fee5-71e1-482d-abed-ce05d4ef5815) · [PDF](grid-fixed-points/paper-v2.pdf) | [Finite checks](grid-fixed-points/) |
| Integer speeds and critical crossover for an inverse-power recurrence | [Diderot v2](https://projectdiderot.com/papers/df4c1e98-7fee-4ec9-8df6-5d889ab286ed) · [PDF](inverse-powers/paper-v2.pdf) | [Source and checks from v1](inverse-powers/) |
| Optimal cuts of random signs and neighborly reorientations of alternating oriented matroids | [Diderot v2](https://projectdiderot.com/papers/4a46c296-977b-4d61-acae-3316d30811be) · [PDF](optimal-cuts/paper-v2.pdf) | [Original preprint](https://projectdiderot.com/papers/488b7d47-390d-4d09-8f3f-d188033e679c) |
| Nonexistence of a labeling of the eight-cell sum-product polyomino | [Diderot v1](https://projectdiderot.com/papers/579383cb-95bf-4dd5-a4b9-5cf6ff1f0856) | [Complete versioned proof package](https://github.com/BBmmo-code/friedman-1018-eight/releases/tag/v1.0.0) |
| Distinct root-to-leaf label sets in perfect binary trees | [Diderot v1](https://projectdiderot.com/papers/1e743aae-5729-48fc-8c0a-2b259ab3e138) · [PDF](pathsets/PathSets.pdf) | [Exact recurrence, certificates and checks](pathsets/) |
| Uniform asymptotics for a two-parameter nonlinear recurrence | [Diderot v1](https://projectdiderot.com/papers/588a8e11-a6ad-41b3-a704-88e7535d5b8c) · [PDF](triangular-recurrence/TriangularRecurrence.pdf) | [Lean proofs for the zero boundary and numerical checks](triangular-recurrence/) |
| Polynomial dimension bounds for wreath products with integer lamps | [Diderot v1](https://projectdiderot.com/papers/8e9b474c-a6c2-4cf6-8809-24119b9dfbe0) · [PDF](wreath-bounds/WreathBounds.pdf) | [Selected lemmas in Lean and finite checks](wreath-bounds/) |
| A quantile interpolation proof of finite conformal perimeter for the Gross embedding | [Diderot v1](https://projectdiderot.com/papers/49b326f4-5c1f-47cd-b12f-928879534eef) · [PDF](gross-perimeter/GrossPerimeter.pdf) | [Source and attribution](gross-perimeter/) · [Earlier proof by asieke](https://github.com/lefttosolve2/open-math-agents/pull/349946) |
| A weighted three-quarter bound for King's hypergraph colouring problem | [Diderot v1](https://projectdiderot.com/papers/58ed68c9-fc99-4696-9b6a-662c3e35fc74) · [PDF](king-colouring/KingColouring.pdf) | [Partial results and reproducible certificates](king-colouring/) · [Original question](https://mathoverflow.net/questions/93972) |

Manuscripts carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Check the applicable notices for software and accompanying data. These are preprints. No claim of priority, external peer review or independent human verification is made. Please use [Issues](https://github.com/BBmmo-code/Diderot-verification/issues) to report a discrepancy.

## Original papers and verification notes

### [A six-family cover of the integer 6-grid](https://projectdiderot.com/papers/83357249-74ae-46ca-8989-d4401bd36d41)

[SixCover.lean](six-cover/SixCover.lean) verifies a six-family cover with diameter at most 336 and separation at least 4, and its consequence for Lemma 3.7 under Definition 1.1 of [arXiv:1008.3868v1](https://arxiv.org/pdf/1008.3868v1). The formalization does not establish minimality of the dimension.

With Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) available, run this from the Lean project root, replacing the source path with the actual path.

```sh
lake env lean -DwarningAsError=true /path/to/six-cover/SixCover.lean
```

The two declarations `SixCover.six_cover` and `SixCover.lemma37_false` report only `propext`, `Classical.choice` and `Quot.sound`.

### [Discrete fixed points and bounded monochromatic paths on integer grids](https://projectdiderot.com/papers/dc0d08e5-7c64-42f6-9757-d750a52ae02d)

[The integer calculation](grid-fixed-points/check_martingale.py) checks the finite martingale bounds for step sizes 5 through 14. The reductions and the other arguments are in the paper.

### [Integer speeds and critical crossover for an inverse-power recurrence](https://projectdiderot.com/papers/f19307a6-80f2-4aa7-a2ad-985f94bd35d2)

[The exact arithmetic check](inverse-powers/check.py) verifies finite initial values and rational bounds used in the manuscript. Compare its output with [exact.txt](inverse-powers/exact.txt). [LaTeX source](inverse-powers/Thresholds.tex) accompanies the analytic arguments.

## Python checks for the grid and inverse-power papers

Run these commands from the root of this collection with Python 3.10 or later and assertions enabled. No third-party Python packages are required.

```sh
python -B -S grid-fixed-points/check_martingale.py
python -B -S inverse-powers/check.py
```

[SHA256SUMS](SHA256SUMS) records the file digests. On systems with GNU coreutils, run `sha256sum -c SHA256SUMS` before changing line endings.
