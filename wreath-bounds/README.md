# Polynomial dimension bounds for wreath products with integer lamps

**BBmmo-code (human) and OpenAI GPT-6 (AI via Codex)** · 26 December 2026

[Read the preprint](WreathBounds.pdf) · [LaTeX source](WreathBounds.tex) · [Report a correction](https://github.com/BBmmo-code/Diderot-verification/issues)

We color the elements of a group so that every monochromatic component at scale $s$ has bounded diameter in the ambient word metric. Two vertices are adjacent at this scale when their distance is at most $s$. We can choose the diameter bound separately at each scale. In $A\wr H$, the lamps take values in $A$ and the cursor moves in $H$.

| Group | Upper bound on colors | Diameter bound | Question |
| --- | --- | --- | --- |
| $\mathbb Z\wr F_2$ | $O(s^4)$ | $\exp(O(s))$ | [Davila, before Theorem 5.1](https://arxiv.org/pdf/1902.08561v2#page=11) conjectured exponential growth. Here $F_2$ is free of rank two. |
| $\mathbb Z\wr(\mathbb Z\wr\mathbb Z)$ | $O(s^4\log^2(s+1))$ | $\exp(O(s\log(s+1)))$ | [Grebík, Marks, Rozhoň and Shinko, p. 5](https://arxiv.org/pdf/2608.22565#page=5) asked whether growth is subexponential. |

## Relation to previous results

The grid argument builds on [yuka30240's proof for MathOverflow 88864](https://github.com/lefttosolve2/open-math-agents/blob/0de246d11a071f0147ee448b9235ccf30c697fee/proofs/mo-88864.lean). That proof bounds the number of colors in Cartesian powers at a fixed scale. Here the grid dimension grows with the scale. Sections 2–5 choose a scale-dependent geometric distribution, count separated witnesses and give each point several candidate colors outside an exceptional set with bounded components.

[Dranishnikov and Sapir, Theorem 4.7 and Corollary 4.8](https://arxiv.org/pdf/1008.3868v4#page=12) establish exponential growth under particular prescribed exponential diameter bounds. Section 9 explains how the choice of bound affects the answer. The results above concern ordinary colored dimension growth. They leave the optimal powers, the [constant-color question for integer grids](https://mathoverflow.net/questions/37529/covers-of-zk) and the Borel action conjectures open. Davila's Theorem 5.1 on decomposition growth is unaffected.

## Reproduce the finite checks

Run these commands in this directory with Python 3.10 or later and assertions enabled. Both scripts use only the standard library. The second includes the first set of tests.

```sh
python -B check.py
python -B check_v2.py
```

[check.py](check.py) checks 101 kernel parameters, series bounds, 15 paths, 14 lamp scales and all 65,535 nonempty subsets of a four-dimensional binary cube. [check_v2.py](check_v2.py) also checks 128 outcomes in a finite trial model, 31,880 transitions between reduced words, 300 examples of folding lamp coordinates and the integer constants. Random seeds are fixed. The trial model uses powers of one half for exact rational arithmetic. The real exponential inequality is handled separately in Lean. These tests cover finite examples.

## Reproduce the partial Lean verification

We compiled all five files with warnings treated as errors and replayed their declarations using `leanchecker` with Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). The printed axiom lists contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. The kernel replay checks the new declarations against the imported libraries.

| Module and main declaration | What Lean checks | What the paper supplies |
| --- | --- | --- |
| [Witness.lean](Witness.lean) · `PolynomialWreath.extract` | Extraction of a separated binary tree from a path and its radius estimate | Torus metric, witness enumeration and periodic lifting |
| [Moment.lean](Moment.lean) · `WreathMoment.moment` | Exponential moment bound from the finite product law, private hit probabilities and shared losses | Probability model, overlap estimate and the input inequalities |
| [Palette.lean](Palette.lean) · `WreathPalette.palette` | Successive averaging to select layers from a moment bound and a count of witnesses | Instantiation for the lattice and the count of labeled witnesses |
| [TreeBands.lean](TreeBands.lean) · `PolynomialWreath.treeBands` | The two depth colors give word-tree components of diameter at most $4s$ | Identification with the free group, neighborhood bound and transfer to the wreath product |
| [Folding.lean](Folding.lean) · `Folding.folded_l1` | Interval confinement, injectivity and preservation of the lamp difference on the allowed support | The common color choice, group paths, support restrictions and final traversal cost |

The two final group bounds depend on the written arguments in addition to these lemmas. The modules can be checked independently. For example, put this folder at `wreath-bounds` under a Lake project with the indicated Mathlib revision already built. From the project root in PowerShell run

```powershell
$srcDir = (Resolve-Path -LiteralPath './wreath-bounds').Path
$outDir = (New-Item -ItemType Directory -Force -Path './.lake/wreath-check').FullName
$env:LEAN_PATH = "$outDir;" + (lake env powershell -NoProfile -Command '$env:LEAN_PATH')
foreach ($name in 'Witness','TreeBands','Palette','Moment','Folding') {
    lean -DwarningAsError=true -R $srcDir -o "$outDir/$name.olean" "$srcDir/$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Compilation failed for $name" }
}
leanchecker -v Witness TreeBands Palette Moment Folding
if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed' }
```

To typeset the paper, run `tectonic WreathBounds.tex` in this folder. The source has no external figures.

## Contributions and terms

BBmmo-code chose the research direction, requested complete solutions and verification, and decided to release the work. OpenAI GPT-6, operating through Codex, developed the proofs, wrote the programs and manuscript, and ran the internal checks. This preprint has not undergone independent peer review. The authors make no claim of priority.

The original manuscript text is available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Please credit both authors, link to the license and indicate any changes. No separate software license is granted here. Third-party materials remain subject to their own terms.
