# The Antiderivative Resolvent of the Weighted-Lift Family of Keller Maps

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.21469624.svg)](https://doi.org/10.5281/zenodo.21469624)

Structure theory of the weighted-lift family of counterexamples to the
Jacobian Conjecture — with machine certificates (SymPy, exact arithmetic)
and Lean 4 / Mathlib formalizations of the computational cores.

**Status: research draft, not peer-reviewed.** Corrections and refutations
are very welcome — please open an issue.

## What is here

Following the refutation of the Jacobian Conjecture by the Alpöge map F₀
(July 19, 2026, announced with Claude Fable; see the
[explainer site](https://jacobianfun.org)) and Gallagher's *weighted-lift
family* generalizing it to all geometric degrees n ≥ 3, this note determines
the complete structure theory of that family:

* **Theorem A (antiderivative resolvent).** The fiber of every member over a
  point with C ≠ 0 is in exact bijection with the simple roots of a single
  univariate polynomial **Φ(w) = P(w) − λw + μ**, where **P is the
  antiderivative of the seed** and λ, μ are explicit monomials in the target
  coordinates. The recipe's boundary conditions on the seed say exactly that
  P has a double root at 0 and a simple root at 1.
* **Theorem B (monodromy).** The geometric monodromy group of *every* member
  is the full symmetric group Sₙ; the pair (n, Sₙ) is realized by an étale
  non-injective self-map of ℂ³ for every n ≥ 3.
* **Theorem C (three laws).** (i) The x-resolvent of every member is
  depressed (fiber x-coordinates sum to zero — the residue theorem applied
  to 1/Φ); (ii) disc ≡ leading coefficient modulo squares; (iii)
  **det J = bc identically for arbitrary seeds** — the Keller property of
  the family is unconditional.
* **Theorem D (sharp radical criterion).** For an étale dominant self-map
  with monodromy G and point stabilizer H, radical closedness forces
  **G = H·[G,G]**. Consequences: degree 2 is impossible, degree 3 forces S₃,
  degree 4 forces A₄ or S₄, and étale Galois covers require perfect deck
  groups — no solvable (in particular abelian) monodromy exists.

Full statements and proofs: [`note-weighted-lift.md`](note-weighted-lift.md).

## Layout

| Path | Contents |
|---|---|
| `note-weighted-lift.md` | The note (statements, proofs, instance table, Chebotarev data) |
| `certificates/` | SymPy certificates, exact arithmetic throughout (see Appendix A of the note) |
| `lean/` | Lean 4 / Mathlib project formalizing the computational cores |

## Lean formalization

Lean 4 / Mathlib (master, pinned by `lean/lake-manifest.json`), no `sorry`
anywhere:

| File | Content |
|---|---|
| `RadicalCriterion.lean` | Theorem D core: `(∃ M ⊇ H, M ≠ ⊤, [G,G] ≤ M) ↔ H ⊔ [G,G] ≠ ⊤`, plus the bridge "contains the commutator ⟺ normal with abelian quotient" |
| `TraceZero.lean` | Theorem C(i) core: Σᵢ 1/∏_{j≠i}(vᵢ−vⱼ) = 0 for n ≥ 2 distinct nodes (top coefficient of Lagrange interpolation) |
| `PhiIdentities.lean` | Theorem A instances: the four Φ-identities over an arbitrary commutative ring (machine-generated; every `ring` obligation pre-verified in SymPy) |
| `DetLaw.lean` | Theorem C(iii) core: the invariant-plane Jacobian J₂ = −bcγ² for an *abstract* seed, via Mathlib's derivation chain rule |
| `FiberResolvent.lean` | Theorem A core: the fiber over `(A, B, C)` with `C ≠ 0` is in exact bijection (`Set.BijOn`) with the simple roots of the resolvent Φ — over an arbitrary field, abstract seed |
| `RadicalDescent.lean` | Theorem D core: radical descent over a UFD — if h^m = u·∏ gᵢ^eᵢ in the fraction field with the gᵢ squarefree, non-unit and pairwise coprime, then m ∣ eᵢ and h = w·∏ gᵢ^(eᵢ/m) for a ring unit w with wᵐ = u (multiplicity counting + integral closedness) |

All six files are built and machine-checked end-to-end
(`Build completed successfully (1890 jobs)`, zero `sorry`).

To build: install [elan](https://github.com/leanprover/elan), then

```
cd lean
lake exe cache get   # or a partial get of the imported modules
lake build
```

## Provenance

* **2026-07-19** — Levent Alpöge announces the counterexample F₀ (joint work
  with Claude Fable, Anthropic).
* **2026-07-20** — Gallagher's weighted-lift family appears on
  [jacobianfun.org](https://jacobianfun.org).
* **2026-07-20/21** — this work: the Φ-theorem, the Sₙ monodromy theorem, the
  three laws, the sharp radical criterion, the determinant law; audit; Lean
  formalization. Independent of the site's authors.

All computer algebra is exact (ℤ/ℚ or 𝔽_p); no floating point enters any
verification. The hand proofs were audited step-by-step before formalization
(three gaps found and closed during the audit; see §3–§4 of the note).

## Authors

MikhailSzh and Claude (Fable 5, Anthropic).

## Citation

Archived at Zenodo; concept DOI resolving to the latest archived version:
[10.5281/zenodo.21469624](https://doi.org/10.5281/zenodo.21469624).
Version DOIs: v0.4 —
[10.5281/zenodo.21477046](https://doi.org/10.5281/zenodo.21477046); v0.3 —
[10.5281/zenodo.21469625](https://doi.org/10.5281/zenodo.21469625).
Citation metadata: [`CITATION.cff`](CITATION.cff).

## License

MIT for code (`certificates/`, `lean/`); CC BY 4.0 for the note.
