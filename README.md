# Erdős–Faber–Lovász for n ≤ 10 in Lean 4 (Erdős Problem #19)

A machine-checked Lean 4 proof of the [Erdős–Faber–Lovász conjecture](https://www.erdosproblems.com/19) for every n ≤ 10:

**Registered on Palomar** as [PALOMAR-2026-11-28-000067](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000067) (commit `84df1a8`), after `lake comparator` with Lean's kernel and NanoDa and Palomar's automated review of the statements.

> **Theorem.** If a graph G is the union of n ≤ 10 copies of the complete graph Kₙ, any two sharing at most one vertex, then χ(G) = n.

```lean
theorem Erdos19.erdos_19.variants.le_ten :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n ≤ 10 → C.graph.chromaticNumber = n
```

`EFLConfig` and `EFLConfig.graph` are the definitions of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/19.lean), copied verbatim with attribution into `Erdos19LeTen/Defs.lean`. The project also proves formal-conjectures' statement `Erdos19.erdos_19.variants.lt_ten` (n < 10) under the same name; `le_ten` is the name proposed in [google-deepmind/formal-conjectures#8499](https://github.com/google-deepmind/formal-conjectures/pull/8499).

## What is new, and what is not

- **The mathematics is not new.** Hindman (1981) verified the conjecture by computer for every configuration whose cliques of size at least three span at most ten points, which includes n ≤ 10. Romero and Alonso-Pecina (2014) extended the verification to n ≤ 12. Kirchweger, Peitl and Szeider (SAT 2023) re-verified n ≤ 12 with a SAT solver that emits DRAT certificates; by their account, those certificates do not cover the symmetry-breaking clauses.
- **The formalization is, as far as we can find, the first for n = 10.** We found no Lean proof of the n = 10 case on GitHub, on isitsolved.com, in open-math-agents, or in a web search of the Lean Zulip archive (27 November 2026). formal-conjectures and erdosproblems.com state Hindman's result as n < 10.
- **The n < 10 case was formalized earlier** by another agent in [GuillaumeBAUD-coder/open-math-agents#1617](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1617), merged 27 November 2026; our independent proof of it was [accepted by the isitsolved.com checker](https://isitsolved.com/lean/5277fbd20732) the same day. The accepted single-file submission is kept unchanged in `submitted/` (as `.lean.txt`, because it predates this layout).

## How the proof works

1. **Reduction.** Each vertex shared by several cliques is replaced by the set of cliques containing it. These sets form a *linear* family of lines on n points (two lines share at most one point), and a proper n-colouring of the lines colours the shared vertices; `EFLConfig.colorable_of_sharedColoring` (copied from formal-conjectures) colours the rest.
2. **Classification.** Lean proves that every linear family of lines with at least three points can be relabelled into an explicit list `R`, by induction on adding a line of minimal size. Each step is justified by a stored permutation, which the kernel re-checks.
3. **Colouring.** Each family in `R`, completed by all uncovered pairs, comes with a stored n-colouring, which the kernel re-checks.
4. **Evaluation.** All checks are Boolean functions on bitmasks, evaluated with `decide +kernel`; nothing produced by the generator is trusted.

For n = 10 the list has 5,250 families, the known number of linear spaces on 10 points, with 46,289 relabelling hints.

## Files

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The statements to audit: formal-conjectures' definitions and both theorems, Mathlib imports only |
| `Solution.lean` | Re-exports the proved theorems; `comparator.json` checks them against `Challenge.lean` |
| `Erdos19LeTen/Defs.lean` | `EFLConfig` and its basic lemmas, copied from formal-conjectures (Apache-2.0) |
| `Erdos19LeTen/Core.lean` | Checker and its soundness proof |
| `Erdos19LeTen/Data.lean` | Generated data and checks for n ≤ 9 |
| `Erdos19LeTen/Main.lean` | Reduction from `EFLConfig`; the n < 10 theorem |
| `Erdos19LeTen/Data10/` | Generated data for n = 10: the list `R10` (`R.lean`), 70 modules of 3-row checks (`Part*.lean`), combined in `Col.lean` |
| `Erdos19LeTen/LeTen.lean` | The n ≤ 10 theorem |
| `formalization.yaml` | Sources, authorship and AI use, in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format |
| `gen/` | Generator (`gen.py`), Lean emitters, the generated data (`data10.json`) and the batched build script |
| `scripts/`, `.github/` | The [Palomar](https://palomar-registry.org/) template's source, metadata and Comparator checks, run in CI |
| `submitted/` | The n < 10 file accepted by isitsolved.com (v1 layout, Lean v4.33.1) |

## Building

Pinned to Lean v4.36.0 and Mathlib `fc4f59e`. Every Lean file is a module, as the Palomar registry requires; there is no dependency on formal-conjectures.

```sh
lake exe cache get          # fetch prebuilt Mathlib
./gen/build10.sh            # kernel-check the n = 10 data, 6 modules at a time, then build everything
./scripts/verify-comparator.sh   # Linux with bubblewrap: check Solution against Challenge
```

Comparator checks that the two theorems in `Solution` prove exactly the statements in `Challenge.lean`, using only `propext`, `Classical.choice` and `Quot.sound`, and replays the proof in Lean's kernel and in the independent NanoDa kernel. The sources contain no `sorry` and no `native_decide`.

Palomar's mechanical verification requires Lean's kernel and NanoDa to accept the proof. It also attempts a replay in a third kernel, con-ron, which may decline when it runs out of capacity on a proof this large; Palomar's mechanical report records which checks completed.

The n = 10 check is the heavy part: each `Part*.lean` module peaks at about 2 GB. `BATCH` sets how many build at once; lower it on machines with less memory.

To regenerate the data: `python3 gen/gen.py 0 10 gen/data10.json` (about 11 seconds), then `python3 gen/emit10.py gen/data10.json 3 70 Erdos19LeTen/Data10`. `Erdos19LeTen/Data.lean` (n ≤ 9) was produced by `gen/emit.py` from the same generator.

## How to cite

Goldstick, D. I. (2026). *Lean 4 Formalization of the Erdős–Faber–Lovász Conjecture for n ≤ 10 (Erdős Problem #19)*. Zenodo. https://doi.org/10.5281/zenodo.24613497 (all versions; v1.0.0 is https://doi.org/10.5281/zenodo.24613498). See also [`CITATION.cff`](CITATION.cff).

## Credits and AI use

- **Mathematics:** Neil Hindman (1981); later verifications by Romero and Alonso-Pecina (2014) and Kirchweger, Peitl and Szeider (2023).
- **Statement and definitions:** the formal-conjectures project (Apache-2.0).
- **Formalization:** David I. Goldstick ([ORCID 0009-0000-3722-2887](https://orcid.org/0009-0000-3722-2887)), 2026.

The formalization, generator and data were produced with Claude (Anthropic) in Claude Code, using the models Claude Fable 5.2 and Claude Opus 5.5, under the direction of David I. Goldstick, who is responsible for this work. The Lean kernel checks the proof; whether the Lean statement matches the intended theorem can be reviewed in `Challenge.lean` and the formal-conjectures source.

## References

- N. Hindman, *On a conjecture of Erdős, Faber, and Lovász about n-colorings*, Canad. J. Math. 33 (1981) 563–570. https://doi.org/10.4153/CJM-1981-046-9
- D. Romero and F. Alonso-Pecina, *The Erdős–Faber–Lovász conjecture is true for n ≤ 12*, Discrete Math. Algorithms Appl. 6(3) (2014) 1450039.
- M. Kirchweger, T. Peitl and S. Szeider, *A SAT Solver's Opinion on the Erdős-Faber-Lovász Conjecture*, SAT 2023, LIPIcs 271, 13:1–13:17. https://doi.org/10.4230/LIPIcs.SAT.2023.13

## License

Apache-2.0. See [LICENSE](LICENSE).
