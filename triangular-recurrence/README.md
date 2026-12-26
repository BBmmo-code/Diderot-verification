# Uniform asymptotics for a two-parameter nonlinear recurrence

BBmmo-code (human) and OpenAI GPT-6 (AI via Codex)

The [paper](TriangularRecurrence.pdf) answers [Jack's two questions](https://math.stackexchange.com/questions/1412290) about a triangular recurrence. Column one refers to a missing column zero. Taking that column to be zero recovers the [scalar recurrence](https://math.stackexchange.com/questions/1250720), whose logarithmic asymptotic was already proved in [Golbez's answer](https://math.stackexchange.com/a/1250956). Section 6 shows how changing the boundary can invalidate the conjectures.

## Formal proof

[Answer.lean](Answer.lean) constructs the array and proves both original conclusions under the zero boundary. For every fixed positive column, the harmonic lower bound holds from the diagonal onward and the ratio to the proposed asymptotic tends to one. Every base raised to a negative power is at least one. The proof uses [ColumnUpper.lean](ColumnUpper.lean), [LowerBound.lean](LowerBound.lean) and [ScalarUpper.lean](ScalarUpper.lean). The uniform expansion, sharp error constant, alternative boundaries and sequential selection interpretation are proved on paper only.

Use Lean 4.33.1 with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From a Lake project root with that Mathlib build available, set `src` to this directory's absolute path. Run the following commands in a POSIX shell. They use a fresh directory for the compiled modules.

```sh
set -e
src=/absolute/path/to/triangular-recurrence
build=$(mktemp -d)
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
for m in ColumnUpper LowerBound ScalarUpper Answer
do
  lean -DwarningAsError=true -R "$src" -o "$build/$m.olean" "$src/$m.lean"
done
leanchecker -v LowerBound ColumnUpper ScalarUpper Answer
```

The three declarations `Triangle.answer`, `Triangle.row_base` and `Triangle.row_answer` should each report only `propext`, `Classical.choice` and `Quot.sound`. The checker replays the four modules against their imported libraries.

## Numerical reproduction

Run these commands in this directory with Python 3.10 or later and assertions enabled. Both scripts use only the standard library.

```sh
python -B -S check.py
python -B -S check_profile.py
```

The first script checks all 320,400 entries through row 800, tests alternative boundaries and prints scaled corrections for columns 1, 2 and 5 through row 1,000,000. The first observed failure of the harmonic bound in the example with both auxiliary bounds occurs at row 44. The second script checks column differences through row 200 and reproduces six residuals by sampling without replacement. These floating-point checks can expose transcription errors. The limit arguments are in the paper.

## Manuscript and attribution

Run `tectonic TriangularRecurrence.tex` to rebuild the [manuscript source](TriangularRecurrence.tex). The PDF was typeset with Tectonic 0.17.0. The [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) notice applies to the article. The verification programs are outside that notice.

BBmmo-code set the objectives, coordinated the project and managed publication. OpenAI GPT-6 and collaborating Codex agents derived the results, wrote the paper and programs, and ran the checks. No independent human review or priority claim is implied. Please use [GitHub Issues](https://github.com/BBmmo-code/Diderot-verification/issues) for questions or corrections.
