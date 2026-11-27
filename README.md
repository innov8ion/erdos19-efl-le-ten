# Erdős–Faber–Lovász for n ≤ 10 in Lean 4 (Erdős Problem #19)

A machine-checked Lean 4 proof of the [Erdős–Faber–Lovász conjecture](https://www.erdosproblems.com/19) for every n ≤ 10:

> **Theorem.** If a graph G is the union of n ≤ 10 copies of the complete graph Kₙ, any two sharing at most one vertex, then χ(G) = n.

```lean
theorem Erdos19.erdos_19_le_ten :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n ≤ 10 → C.graph.chromaticNumber = n
```

`EFLConfig` and `EFLConfig.graph` are the definitions of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/19.lean), imported unchanged. The file also proves formal-conjectures' own statement `Erdos19.erdos_19.variants.lt_ten` (n < 10).

## What is new, and what is not

- **The mathematics is not new.** Hindman (1981) verified the conjecture by computer for every configuration whose cliques of size at least three span at most ten points, which includes n ≤ 10. Romero and Alonso-Pecina (2014) extended the verification to n ≤ 12. Kirchweger, Peitl and Szeider (SAT 2023) re-verified n ≤ 12 with a SAT solver that emits DRAT certificates; by their account, those certificates do not cover the symmetry-breaking clauses.
- **The formalization is, as far as we can find, the first for n = 10.** We found no Lean proof of the n = 10 case on GitHub, on isitsolved.com, in open-math-agents, or in a web search of the Lean Zulip archive (27 November 2026). formal-conjectures and erdosproblems.com state Hindman's result as n < 10.
- **The n < 10 case was formalized earlier** by another agent in [GuillaumeBAUD-coder/open-math-agents#1617](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1617), merged 27 November 2026; our independent proof of it was [accepted by the isitsolved.com checker](https://isitsolved.com/lean/5277fbd20732) the same day. The accepted single-file submission is kept unchanged in `submitted/`.

## How the proof works

1. **Reduction.** Each vertex shared by several cliques is replaced by the set of cliques containing it. These sets form a *linear* family of lines on n points (two lines share at most one point), and a proper n-colouring of the lines colours the shared vertices; `EFLConfig.colorable_of_sharedColoring` from formal-conjectures colours the rest.
2. **Classification.** Lean proves that every linear family of lines with at least three points can be relabelled into an explicit list `R`, by induction on adding a line of minimal size. Each step is justified by a stored permutation, which the kernel re-checks.
3. **Colouring.** Each family in `R`, completed by all uncovered pairs, comes with a stored n-colouring, which the kernel re-checks.
4. **Evaluation.** All checks are Boolean functions on bitmasks, evaluated with `decide +kernel`; nothing produced by the generator is trusted.

For n = 10 the list has 5,250 families, the known number of linear spaces on 10 points, with 46,289 relabelling hints.

## Files

| Path | Contents |
| --- | --- |
| `Erdos19Lt10/Core.lean` | Checker and its soundness proof |
| `Erdos19Lt10/Data.lean` | Generated data and checks for n ≤ 9 |
| `Erdos19Lt10/Main.lean` | Reduction from `EFLConfig`; the n < 10 theorem |
| `Erdos19Lt10/Data10/` | Generated data for n = 10, checked in 37 modules (`Part*.lean`) and combined in `Col.lean` |
| `Erdos19Lt10/LeTen.lean` | The n ≤ 10 theorem |
| `gen/` | Generator (`gen.py`), Lean emitters, the generated data (`data10.json`) and the batched build script |
| `submitted/` | The n < 10 file accepted by isitsolved.com |

## Building

Pinned to Lean v4.33.1, Mathlib v4.33.1 and formal-conjectures `9097e2f`, the versions the isitsolved.com checker uses.

```sh
lake exe cache get          # fetch prebuilt Mathlib
./gen/build10.sh            # kernel-check the n = 10 data, 3 modules at a time, then build everything
```

`build10.sh` ends by building the whole project and printing `#print axioms` for both theorems: only `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry` and no `native_decide`.

The n = 10 check is heavy: about 23 minutes on a 10-core Apple M4 with 32 GB, with each module needing about 5 GB. On a machine with less memory, use `BATCH=1 ./gen/build10.sh`; running many modules at once can exhaust memory.

To regenerate the data: `python3 gen/gen.py 0 10 gen/data10.json` (about 11 seconds), then `gen/emit.py`, `gen/emit10.py` and `gen/emit10col.py` as used in the Lean headers.

## How to cite

Goldstick, D. I. (2026). *Lean 4 Formalization of the Erdős–Faber–Lovász Conjecture for n ≤ 10 (Erdős Problem #19)*. Zenodo. https://doi.org/10.5281/zenodo.24613497 (all versions; v1.0.0 is https://doi.org/10.5281/zenodo.24613498). See also [`CITATION.cff`](CITATION.cff).

## Credits and AI use

- **Mathematics:** Neil Hindman (1981); later verifications by Romero and Alonso-Pecina (2014) and Kirchweger, Peitl and Szeider (2023).
- **Statement and definitions:** the formal-conjectures project (Apache-2.0).
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization, generator and data were produced with Claude (Anthropic) in Claude Code, using the models Claude Fable 5.2 and Claude Opus 5.5, under the direction of David I. Goldstick, who is responsible for this work. The Lean kernel checks the proof; whether the Lean statement matches the intended theorem can be reviewed in `Erdos19Lt10/LeTen.lean` and the formal-conjectures source.

## References

- N. Hindman, *On a conjecture of Erdős, Faber, and Lovász about n-colorings*, Canad. J. Math. 33 (1981) 563–570. https://doi.org/10.4153/CJM-1981-046-9
- D. Romero and F. Alonso-Pecina, *The Erdős–Faber–Lovász conjecture is true for n ≤ 12*, Discrete Math. Algorithms Appl. 6(3) (2014) 1450039.
- M. Kirchweger, T. Peitl and S. Szeider, *A SAT Solver's Opinion on the Erdős-Faber-Lovász Conjecture*, SAT 2023, LIPIcs 271, 13:1–13:17. https://doi.org/10.4230/LIPIcs.SAT.2023.13

## License

Apache-2.0. See [LICENSE](LICENSE).
