# Code that comes from other projects

| Files here | Source | Commit | Changes |
|---|---|---|---|
| `Osgood/` | [`ray`](https://github.com/girving/ray), Geoffrey Irving, Apache 2.0 | `53f1708` | pruned, two variables only |
| `Cousin/{Defs,Principal,One,Splitting,Two}.lean` | `TesiOrtegaCerda/Chapter0/{Defs,Principal,CousinOne,Splitting,CousinTwo}.lean` of the formalization of J. Ortega-Cerdà's thesis (MR2714969), Apache 2.0 | `0aead2f` | namespace; the bidisc is written `ball 0 1`; the definition `SameDivisorOn` is the one of this project; the current of a divisor is left out |
| `Factorization/{Coprime,Gluing}.lean` | `Chapter2/Alexander/{Coprime,Gluing}.lean`, same | `0aead2f` | namespace |
| second half of `Theorem3.lean` | `Chapter2/Alexander/Theorem23.lean`, same | `0aead2f` | rewritten: the hypothesis is now only the equality of the multiplicities at the points of `Δ_r` (there: equality of the divisors near each point) |
| `Rudin/*.lean`, `Proposition2.lean` | `Chapter2/Torus/*.lean`, same | `0aead2f` | namespace; `proposition2` and `rudin_polydisc` are new statements in the language of this project |
| `Examples/{CircleSum,AmarFunction}.lean` | `Chapter2/Complements/{CircleSum,AmarFunction}.lean`, same | `0aead2f` | namespace; `amar_example` is new |
| `Examples/{InfiniteAreaParseval,InfiniteArea}.lean` | `Chapter2/Complements/{InfiniteAreaParseval,InfiniteArea}.lean`, same | after `0aead2f` | namespace; `InfiniteArea.lean` is from the working copy of 2026-12-25, with a long proof split |

All paths of the first column are inside `CharpentierOrtegaCerda/`. The thesis and this paper have an author in common, and
its formalization contains in turn a copy of this library (commit `70df5e7`), from which the port to Lean v4.37 was taken.

The general tools come from [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.4.0` and Tau Ceti, which are
dependencies and not copies.
