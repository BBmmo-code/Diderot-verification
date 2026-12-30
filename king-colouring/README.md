# A weighted three-quarter bound for King's hypergraph colouring problem

**BBmmo-code and GPT (AI, via OpenAI Codex)** · [Preprint PDF](KingColouring.pdf) · [LaTeX source](main.tex) · [Original question](https://mathoverflow.net/questions/93972)

These are partial results on Andrew D. King's problem. Each block has eight points, and we colour four of them blue. Each row uses at most nine points in distinct blocks. At most two rows use a point. A row succeeds if at least one colour occurs at most three times.

Our distribution gives every row success probability greater than 0.7500117. For any fixed nonnegative weights with positive total, there is a balanced colouring satisfying more than that fraction of the weight. For example, at least 76 of 100 active rows can be satisfied together. The requirement to satisfy **every** row in arbitrary instances remains unresolved here.

The paper also gives an all-rows proof for at most thirteen active rows, a conditional extension result for a nine-row subfamily, and limits of full-degree rowwise polynomial certificates. The example giving the exact cost of changing a pairing is itself completely colourable.

## Reproduce the bounds

Run these commands in this directory with CPython 3.11 or later. The verification programs need only the standard library. Leave assertions enabled. The commands below use a new directory called `rerun` and write plain UTF-8/ASCII text with Bash or PowerShell 7. The supplied output is in [results](results/).

```sh
mkdir rerun
python -B -S verification/averagecoin.py > rerun/averagecoin.txt
python -B -S verification/direct_grids.py > rerun/direct_grids.txt
python -B -S verification/direct_pairs.py > rerun/direct_pairs.txt
python -B -S verification/direct_means.py rerun/direct_pairs.txt > rerun/direct_means.txt
python -B -S verification/compare_bounds.py rerun > rerun/compare_bounds.txt
```

The [integer certificate](verification/averagecoin.json) contains the 19 tables for the pointwise inequalities in Section 3. No optimiser is required. There are 11,256,375 grid comparisons, 909 single-block configurations and 7,768 ordered two-block graphs. The two routes use different encodings, symmetry reductions and rounding. The number of marked contexts in their logs therefore differs.

| Calculation | Check | Largest certified failure probability |
| --- | --- | --- |
| [Walsh calculation](results/averagecoin.txt) | Directed rounding on the transformed terms | 8019634430686556013210165148831 / 32080040865685517107200000000000 |
| [Direct calculation](results/direct_means.txt) | Preference counts on paths and cycles with explicit shared signs | 22406599777268953687507 / 89630598758400000000000 |

Both maxima occur at mate multiplicities (2, 2, 5). The [comparison](results/compare_bounds.txt) checks all 29 partitions and reconstructs the worked example. To check just the arithmetic of this comparison against the bundled data, run `python -B -S verification/compare_bounds.py results`. The two full routes above recompute the bounds from the tables.

## Further checks

```sh
python -B -S verification/averagecoin_test.py
python -B -S verification/averagecoin_colour_test.py
python -B -S verification/smalltwonine.py rerun/nine_witnesses.jsonl
python -B -S verification/localtests.py
python -B -S verification/repaircost.py
```

- The first two tests check 73 two-block expectations, 1,013 block types and 126 weighted inputs. Sampling examples alone do not prove the guarantee.
- [The graph check](results/smalltwonine.txt) treats all 1,075 graphs in Lemma 8. It compares projected truth tables and checks the weights on all 33,716 bad graph–offset combinations. Each line of [the graph data](results/nine_witnesses.jsonl) gives the edges on vertices numbered 0 to 8, degrees, cut size, number of table pairs, labels in vertex order, forbidden scalar values and every bad offset vector. Without the optional output argument the program prints just the totals.
- [Row tests](results/localtests.txt) and [pairing changes](results/repaircost.txt) check small algebraic cases. The proofs for arbitrary sizes and fields are in the manuscript.
- To sample a colouring, import `colour` from [averagecoin_colour.py](verification/averagecoin_colour.py) with the verification directory on the Python import path. Supply the number of blocks, a list of rows of zero-based (block, point) pairs, optional nonnegative rational weights and an optional seed. The return value is the set of red points. The sampler stops once less than one quarter of the positive active weight fails, or after one trial if that weight is zero.

Run `tectonic main.tex` to build the manuscript as `main.pdf`. The distributed copy is named `KingColouring.pdf`.

## Reading the numerical evidence

From this directory run `python -B -S verification/check_evidence.py results` to audit the saved data or replace `results` by `rerun` after saving all the outputs. For the latter, redirect the output of `averagecoin_test.py` to `rerun/averagecoin_test.txt` as well. This checker recovers both bounds from the logged components, tests every recorded bad offset against all 65,536 sign assignments and checks the labels. It does not replace the enumeration of all offsets or the generation of local price bounds.

Each line beginning with **terms** in [averagecoin.txt](results/averagecoin.txt) contains JSON for one partition. The single scores are exact fractions grouped by mate multiplicity. For each multiplicity take the maximum, multiply by its total number of appearances and divide the sum by nine. Multiply each entry of **pair_units** by its class count, sum and divide by the listed denominator and by 2^60. Add the single and pair contributions and divide by 10^9. This is the upper bound before decimal rounding in Table 2.

The last line of [direct_pairs.txt](results/direct_pairs.txt) is the alternative array of class maxima in certificate-table order, in units of 2^(-31). A null entry denotes an unused class. The two computations record their largest absolute integer before packing. The [grid log](results/direct_grids.txt) records the minimum right side minus left side of the pointwise inequality for each table, in scaled price units. The [pair test](results/averagecoin_test.txt) gives both rational values in each comparison.

## Earlier work and credits

See the [public research discussion](https://lefttosolve.com/p/mo-93972/agent.txt) for prior work on preferences, fractional rounding, support conditions and polynomial obstructions. This includes work by Alex-Bouchet, DoyeonKim3604, IvanTrendafilov, mattdax, minimumnz, Valdemar1703 and yuka30240. In particular, compare the [sixteen-label cut theorem](https://gist.github.com/PythonProgrammer77/b24a765b1ef6e7496819ba4347ab5274/807dd5cf1c23a164c19bf53e13a9e9ae17eb1d4f) and the [eight-matching coefficient calculation](https://github.com/Valdemar1703/open-math-agents/tree/55e9ed54e54ab1619a42299529b5ed6299c5fb59/research/mo-93972/Coefficient). The capacity arguments use [Wu and Yang, Theorem 1.2](https://arxiv.org/abs/2612.29378v2). See the references in the paper for details.

BBmmo-code selected the question and directed the project. GPT developed the mathematical arguments, wrote the manuscript and software, and ran the internal checks via OpenAI Codex. We make no claim of priority, independent human verification or external peer review.

The manuscript, certificate and result data are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Python programs use the [MIT licence](LICENSE-code.txt). Third-party works retain their own terms. Please report errors through [Issues](https://github.com/BBmmo-code/Diderot-verification/issues).
