# Lean 4 formalization: exact t-wise independent permutation families

Lean 4 / Mathlib (Lean v4.36.0) formalization for the paper *Exact t-wise independent permutation
families of size n^{O(t)} in deterministic time n^{O(t)}* (Dilan Pocesta), and for Section 2 of the
longer manuscript *Canonical local signed permutation designs and deterministic exact multisets*.

The paper is in [`paper/`](paper/) ([PDF](paper/twise_permutation_families.pdf)).

- `CanonicalSigned`: the canonical integral signed design and its properties.
- `TWisePerm`: the existence part of Theorem 1.1 of the paper: one set of at most
  `n^{4t} + n^{2t}` permutations that supports an exact `t`-wise independent multiset of every size
  `M ≥ 2 n^{9t}` divisible by `(n)_t`, and of some size `0 < M₀ < 2 n^{9t}`.

The development contains no `sorry`, and the audited declarations use only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. The deterministic algorithm and its running time
are not formalized.

**Authorship and use of AI.** The mathematics, the Lean code and the text were produced by AI
systems under Dilan Pocesta's direction. Dilan Pocesta is not a specialist in the area and has not
checked the mathematics independently; no human expert has reviewed the proofs or checked that the
formal statements match the paper.

## `CanonicalSigned` (Section 2 of the manuscript)

All theorems are proved for **arbitrary `n` and `s`** using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Manuscript result | Lean 4 declaration | Module |
|---|---|---|
| Length generating polynomial $F_q(z) = \prod_{j=0}^{q-1}(1+jz)$ | `CanonicalSigned.sum_X_pow_transpLen` | `CanonicalSigned/PermLength.lean` |
| Partial-map completion polynomial $z^{s-c} F_{n-s}(z)$ | `CanonicalSigned.extPerm_length_poly` | `CanonicalSigned/PermLength.lean` |
| Theorem 2.1 — Exact $s$-tuple counts $\sum_{\pi(a)=b} \theta_\pi = 1$ | `CanonicalSigned.thm_jm_signed_exact` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.1 — Total mass $\sum_\pi \theta_\pi = (n)_{\underline{s}}$ | `CanonicalSigned.thm_jm_signed_total_mass` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.1 — Exact $s$-wise uniform law & centrality | `CanonicalSigned.canonicalLaw_isExact`, `CanonicalSigned.theta_conj` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.1 — Uniform bounds $\|B_s\| \le n^{2s}$, $\sum \|\theta_\pi\| \le n^{2s}$ | `CanonicalSigned.thm_jm_signed_ball_card_le`, `CanonicalSigned.thm_jm_signed_norm_le` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.2 — Uniqueness on $B_s$ (real-valued, no centrality/rationality) | `CanonicalSigned.thm_jm_unique` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.2 — Full support on $B_s$ for $n \ge s + 3$ | `CanonicalSigned.thm_jm_full_support` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.3 — Exact total variation $\binom{n-2}{s}$ for $s \le n - 2$ | `CanonicalSigned.thm_jm_exact_int_norm`, `CanonicalSigned.thm_jm_exact_tv` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.3 — Upper endpoints $s \ge n - 1$ (full group sum, TV $= 1$) | `CanonicalSigned.thm_jm_top_endpoints` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.4 — Least common denominator $(n)_{\underline{s}}$ | `CanonicalSigned.thm_jm_sharp_denominator` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.4 — Optimal transposition radius $\min(s, n - 1)$ | `CanonicalSigned.thm_jm_sharp_transp_radius` | `CanonicalSigned/SignedDesign.lean` |
| Theorem 2.4 — Optimal moved-point radius $\min(2s, n)$ ($n \ge 2$) | `CanonicalSigned.thm_jm_sharp_moved_radius` | `CanonicalSigned/SignedDesign.lean` |

## Theorem 1.1 of the focused paper (`TWisePerm`)

The library `TWisePerm` formalizes the existence part of Theorem 1.1 of the paper:
the set size bound, the threshold `2 n^{9t}` and the small family of size `M₀ < 2 n^{9t}`.
The algorithm and its running time are not formalized. All declarations below use only
`propext`, `Classical.choice` and `Quot.sound` (`lake env lean TWisePerm/AxiomsCheck.lean`).

| Paper result | Lean 4 declaration | Module |
|---|---|---|
| Whitened setting of Section 3 | `TWisePerm.KData` | `TWisePerm/Setting.lean` |
| Lemma 3.1 (frame) | `TWisePerm.KData.exists_frame` | `TWisePerm/Frame.lean` |
| Lemma 3.2 (positive law with reserve) | `TWisePerm.KData.exists_reserve_law` | `TWisePerm/Frame.lean` |
| Box reduction (Carathéodory step) | `TWisePerm.exists_box_reduction` | `TWisePerm/Caratheodory.lean` |
| Lemma 4.1 (rounding) | `TWisePerm.KData.exists_rounding` | `TWisePerm/Rounding.lean` |
| Theorem 4.2 (integer repair) | `TWisePerm.KData.integer_repair` | `TWisePerm/Repair.lean` |
| Orthonormal basis of `W_t` | `TWisePerm.permKData` | `TWisePerm/PermBasis.lean` |
| Integrality of the kernel of `W_t` | `TWisePerm.permK_int` | `TWisePerm/PermIntegral.lean` |
| Signed design moments | `TWisePerm.theta_e_mul`, `TWisePerm.theta_e` | `TWisePerm/PermSigned.lean` |
| Theorem 1.1 (existence and sizes) | `TWisePerm.main` | `TWisePerm/Main.lean` |

## Build and Verify

```sh
lake exe cache get
lake build
lake env lean CanonicalSigned/AxiomsCheck.lean
lake env lean TWisePerm/AxiomsCheck.lean
```
