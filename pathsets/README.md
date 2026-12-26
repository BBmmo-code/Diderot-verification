# Distinct root-to-leaf label sets in perfect binary trees

**BBmmo-code (human) and GPT (AI, via OpenAI Codex)** · 26 December 2026

[Read the paper](PathSets.pdf) · [Part I source](pathsets.tex) · [Part II source](transition/transition.tex) · [Report a question or correction](https://github.com/BBmmo-code/Diderot-verification/issues)

A single perfect binary tree has $r$ levels and $n$ available labels. Each root-to-leaf path must have $r$ different labels. How many distinct unordered path sets can occur at once? This is [Nizbel99’s question on Mathematics Stack Exchange](https://math.stackexchange.com/questions/2795835/). For instance, the elementary counting bound in pancho’s comment gives 15 when $n=7,r=5$. The exact maximum is 14.

| Pages | Results |
| --- | --- |
| 1–9 · Part I | An integer matrix recurrence for every input, recovery of an optimal labelling, a construction for fixed omission size and explicit formulae through seven omissions. |
| 10–17 · Part II, §§1–7 | For $d=n-r$ at least 43, the exact onset of the eventual binomial formula and the deficit from the previous threshold onwards. The bound 43 is sufficient. |
| 18–20 · Part II, §8 | All cases with eight omissions, proved by three full trees, fourteen extensions and a matching argument. |
| 20–23 · Part II, §§9–10 | An expression of fixed arithmetic length for the optimum and the arc multiplicities of a witness. The integers can be extremely large. |

Section and equation numbers restart in Part II. The root is at level 1. Fix its label as $m=n-1$, then label the $k=r-1$ edges per path with symbols from $0$ through $m-1$. Each path omits $d=m-k$ symbols. Scripts describing certificates use $m,d$ unless indicated otherwise.

## Look up a value

Run the commands here from the `pathsets` directory. Use Python 3.10 or later with assertions enabled throughout. The verification scripts use the standard library. The second part also needs JDK 21. No certificate check requires a network connection, a solver or a new search.

```text
python -B transition/value_plus.py 7 5
python -B transition/value_plus.py 28 21
python -B transition/value_plus.py 32 24
python -B transition/value_plus.py 47 39
```

These return 14, 807285, 7152346 and 251565996. The arguments are $n,r$. Outside the covered short formulae the program identifies the general expression and, where applicable, a proved upper bound. It skips direct evaluation of the large expression. The earlier `value.py` covers Part I only.

The full-leaf shortcut in `value_plus.py` uses the product construction of Part I, §5. At omission sizes 1 through 8 the available edge depths are 1, 3, 6, 9, 12, 16, 19 and 22. For larger $d$, take $q=\lceil d/8\rceil$. When $6q\le d$, split $d$ into $q$ parts of sizes 6 to 8. Their depths sum to $3d-2q$. For $d=9,10,11$ use 8 and the remainder. For 17 use 8, 8 and 1. Taking subtrees gives every shorter depth.

## Check the 15 trees in Part I

```text
python -B verify_paper.py
python -B seed4_check.py
python -B seven_check.py
```

Each certificate lists vertices in breadth-first order, starting with the root at index 1. The children of position $i$ have indices $2i$ and $2i+1$. The two smallest trees are embedded in the paper and in `verify_paper.py`. The remaining trees use integer arrays in JSON or unsigned bytes without a header in the binary files. The programs check legality, output counts and the necessary prefix obstructions. At $m=27,d=7$, 1,048,576 paths give 807,285 outputs. At $m=30,d=7$, 8,388,608 paths give 1,893,294 outputs.

A second implementation compares the realised sets to the accessible sets for the larger certificates. Additional checks exercise the recurrence, witnesses and deterministic construction. Large construction examples use samples. The proofs in the paper establish the unbounded cases.

```text
python -B auditseed_trees.py
python -B auditseed_trees.py 26 27 28 29 30
python -B matrix_exact.py 5 4
python -B audit_matrices.py
python -B exact.py 7 5
python -B check_exact.py
python -B enum_check.py
python -B construct_check.py
python -B construct_mod.py 4 --m 31 --missing 0 2 3 4
```

The matrix calculation returns the trace coefficients in ascending degree. The alternative representative-family algorithm in `exact.py` prints a complete attaining tree for small inputs. [Recorded Part I checks](verification.txt) include these runs and examples of the Part I lookup.

## Check Part II

Run these commands from the [transition](transition/) subdirectory. Use the same working directory for compilation and replay.

```text
cd transition
python -B fixed_check.py
python -B referee_ball.py
python -B bound45_check.py
python -B eight_check.py
python -B lift_prefix.py
javac -encoding UTF-8 Replay.java audit8Rank.java audit8.java
java -Xmx2200m Replay
```

The first three scripts exercise the arithmetic identities on small inputs, check the ball construction in finite cases and verify inequalities used in the probability bounds. The next two verify every path in the three full eight-omission certificates and check all fifteen seven-level prefixes. Each binary certificate uses the format above. The fourteen `step*.txt` files describe reserved blocks and donor assignments. Part II, §8.3 specifies the deterministic completion. The final replay row is `46 2 1771 44156090 251565996`.

For the second implementation, keep the same directory and run the following commands in sequence.

```text
java -Xmx1600m audit8Rank
java -Xmx3000m audit8
python -B audit8_bounds.py
```

The rank check visits all 260,932,815 eight-element subsets of the 46 labels. The second replay tracks a complete leaf address for each realised set. The final line is `k=8 masks=260932815 blocked=9366819`. The last Python script checks additional, weaker bounds from the derivation. [Recorded Part II checks](transition/verification.txt) include both Java implementations. The recorded commands use a temporary class directory, shown as `classes`, and two active processors. The programs run sequentially. Allow memory for the indicated Java heap and system overhead.

## Files, credit and contact

[SHA256SUMS.txt](SHA256SUMS.txt) lists the SHA-256 digest of every other distributed file. Verify it from the package root with `sha256sum -c SHA256SUMS.txt` where available. Use the original file bytes, including line endings. To rebuild the 23-page PDF, run `python -B make_pdf.py` in the package root with Tectonic, PyMuPDF and ReportLab installed. Tectonic may need to download TeX resources on first use.

BBmmo-code set the research goal, requested a complete solution and verification, and made the publication decision. GPT, via OpenAI Codex, developed the proofs, searched for certificates, wrote the programs and manuscript, and ran internal checks. We make no priority claim and have received no external peer review.

The original paper and original certificate data use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying programs are supplied for reproducibility without a separate software licence. See the [licence and attribution notice](LICENSE.md). For correspondence, use [repository issues](https://github.com/BBmmo-code/Diderot-verification/issues).
