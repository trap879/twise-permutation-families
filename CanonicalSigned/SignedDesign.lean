import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.CardEmbedding
import CanonicalSigned.Homogeneous
import CanonicalSigned.PermLength

/-!
# The Canonical Local Signed Permutation Design (Section 2 of `paper/signed.tex`)

Complete machine-checked formalization of all four theorems of Section 2 for arbitrary `n, s`:

* **Theorem 2.1 (`thm_jm_signed_exact`, `thm_jm_signed_total_mass`, `thm_jm_signed_uniform_bounds`)**:
  The integer group-algebra element `Θ_{n,s}` satisfies `∑_{π(a)=b} θ_π = 1` for every `a, b ∈ Ω_s`,
  total mass `∑_π θ_π = (n)_s`, centrality, support in `B_s` (moving at most `2s` points), and
  `|B_s| ≤ n^(2s)`, `∑_π |θ_π| ≤ n^(2s)`.
* **Theorem 2.2 (`thm_jm_unique`, `thm_jm_full_support`)**:
  `Θ_{n,s} / (n)_s` is the unique real-valued signed `s`-wise uniform law supported on `B_s`
  (no centrality or rationality assumptions), and for `n ≥ s + 3` its support is all of `B_s`.
* **Theorem 2.3 (`thm_jm_exact_norm`, `thm_jm_exact_norm_top`)**:
  For `1 ≤ s ≤ n - 2`, `∑_π |θ_π| = (n)_s * C(n - 2, s)` and `‖Θ_{n,s} / (n)_s‖₁ = C(n - 2, s)`.
  For `s ≥ n - 1` (`s ≤ n`), `Θ_{n,s}` is the full group sum and `‖Θ_{n,s} / (n)_s‖₁ = 1`.
* **Theorem 2.4 (`thm_jm_sharp_denominator`, `thm_jm_sharp_transp_radius`, `thm_jm_sharp_moved_radius`)**:
  Simultaneous optimality of common denominator `(n)_s`, maximum transposition length `min(s, n - 1)`,
  and (for `n ≥ 2`) maximum moved points `min(2s, n)`.
-/

namespace CanonicalSigned

open scoped BigOperators
open Equiv Equiv.Perm Finset Polynomial

/-- The transposition ball `B_s = {π ∈ S_n : ℓ(π) ≤ s}`. -/
noncomputable def ball (n s : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (fun π : Perm (Fin n) => transpLen π ≤ s)

/-- Integer coefficient `θ_π = [π] Θ_{n,s}` of the canonical signed design. -/
noncomputable def theta (n s : ℕ) (π : Perm (Fin n)) : ℤ :=
  if transpLen π ≤ s then alpha n s (transpLen π) else 0

/-- The normalized signed probability law `Θ_{n,s} / (n)_s` over `ℝ`. -/
noncomputable def canonicalLaw (n s : ℕ) (π : Perm (Fin n)) : ℝ :=
  (theta n s π : ℝ) / (n.descFactorial s : ℝ)

/-- Definition of an exact signed `s`-wise uniform probability law on `S_n`. -/
def IsExactSignedLaw (n s : ℕ) (μ : Perm (Fin n) → ℝ) : Prop :=
  (∑ π : Perm (Fin n), μ π = 1) ∧
  ∀ (a b : Fin s ↪ Fin n), ∑ π ∈ extPerm a b, μ π = 1 / (n.descFactorial s : ℝ)

/-! ### Helper: `Fintype.card (Fin s ↪ Fin n) = n.descFactorial s` -/

lemma card_fin_embedding (n s : ℕ) :
    Fintype.card (Fin s ↪ Fin n) = n.descFactorial s := by
  simp

lemma descFactorial_pos_of_le {n s : ℕ} (h : s ≤ n) : 0 < n.descFactorial s :=
  Nat.descFactorial_pos.mpr h

/-! ### Theorem 2.1: Exactness, total mass, centrality, and uniform bounds -/

/-- Centrality: `theta n s (σ * π * σ⁻¹) = theta n s π`. -/
theorem theta_conj (n s : ℕ) (σ π : Perm (Fin n)) :
    theta n s (σ * π * σ⁻¹) = theta n s π := by
  simp [theta, transpLen_conj]

theorem theta_eq_zero_of_gt {n s : ℕ} {π : Perm (Fin n)} (h : s < transpLen π) :
    theta n s π = 0 := by
  simp [theta, Nat.not_le.mpr h]

theorem transpLen_le_of_theta_ne_zero {n s : ℕ} {π : Perm (Fin n)} (h : theta n s π ≠ 0) :
    transpLen π ≤ s := by
  by_contra hlt
  exact h (theta_eq_zero_of_gt (Nat.lt_of_not_ge hlt))

theorem card_support_le_of_theta_ne_zero {n s : ℕ} {π : Perm (Fin n)} (h : theta n s π ≠ 0) :
    π.support.card ≤ 2 * s := by
  have h1 := card_support_le_two_mul_transpLen π
  have h2 := transpLen_le_of_theta_ne_zero h
  omega

/-- **Theorem 2.1 (Exact tuple counts)**:
For every `s ≤ n` and every pair of ordered `s`-tuples `a, b ∈ Ω_s`,
`∑_{π : π(a) = b} θ_π = 1`. -/
theorem thm_jm_signed_exact {n s : ℕ} (hsn : s ≤ n) (a b : Fin s ↪ Fin n) :
    ∑ π ∈ extPerm a b, theta n s π = 1 := by
  obtain ⟨⟨c, hcle, hpoly⟩, _⟩ := extPerm_length_poly s a b
  rw [Fintype.card_fin] at hpoly
  -- Partition `extPerm a b` by `transpLen π`:
  have hfiber :
      ∑ π ∈ extPerm a b, theta n s π =
      ∑ l ∈ Finset.range (c + 1),
        ((extPerm a b |>.filter (fun π => transpLen π = s - c + l)).card : ℤ) *
          alpha n s (s - c + l) := by
    -- First drop terms with `transpLen π > s`:
    have hfilt :
        ∑ π ∈ extPerm a b, theta n s π =
        ∑ π ∈ (extPerm a b).filter (fun π => transpLen π ≤ s), alpha n s (transpLen π) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π _
      rfl
    rw [hfilt]
    -- Every `π ∈ extPerm a b` has `s - c ≤ transpLen π` (since `hpoly` has factor `X^(s-c)`).
    have hge : ∀ π ∈ extPerm a b, s - c ≤ transpLen π := by
      intro π hπ
      by_contra hlt
      push Not at hlt
      have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff (transpLen π)) hpoly
      rw [coeff_finset_sum_eq] at hcoeff
      simp only [Polynomial.coeff_X_pow] at hcoeff
      have hlhs : (1 : ℤ) ≤ ∑ τ ∈ extPerm a b, if transpLen π = transpLen τ then (1 : ℤ) else 0 := by
        calc (1 : ℤ) = (if transpLen π = transpLen π then (1 : ℤ) else 0) := by simp
          _ ≤ ∑ τ ∈ extPerm a b, if transpLen π = transpLen τ then (1 : ℤ) else 0 :=
              Finset.single_le_sum (f := fun τ => if transpLen π = transpLen τ then (1 : ℤ) else 0)
                (fun τ _ => by split_ifs <;> norm_num) hπ
      have hrhs : (Polynomial.X ^ (s - c) * prodPoly (n - s)).coeff (transpLen π) = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [show ¬ s - c ≤ transpLen π by omega]
      linarith
    -- Group by `l = transpLen π - (s - c) ∈ Finset.range (c + 1)`.
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (extPerm a b).filter (fun π => transpLen π ≤ s))
      (t := Finset.range (c + 1))
      (g := fun π => transpLen π - (s - c))
      (by
        intro π hπ
        rw [Finset.mem_filter] at hπ
        have := hge π hπ.1
        rw [Finset.mem_range]; omega)]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    have hset :
        ((extPerm a b).filter (fun π => transpLen π ≤ s)).filter
          (fun π => transpLen π - (s - c) = l) =
        (extPerm a b).filter (fun π => transpLen π = s - c + l) := by
      ext π
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have := hge π h1
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, by omega⟩
    rw [hset]
    calc ∑ π ∈ (extPerm a b).filter (fun π => transpLen π = s - c + l), alpha n s (transpLen π)
        = ∑ _π ∈ (extPerm a b).filter (fun π => transpLen π = s - c + l), alpha n s (s - c + l) := by
          apply Finset.sum_congr rfl
          intro π hπ
          rw [(Finset.mem_filter.mp hπ).2]
      _ = (((extPerm a b).filter (fun π => transpLen π = s - c + l)).card : ℤ) *
            alpha n s (s - c + l) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  -- Identify the fiber cardinalities with `(prodPoly (n - s)).coeff l` from `hpoly`!
  have hcount : ∀ l ∈ Finset.range (c + 1),
      (((extPerm a b).filter (fun π => transpLen π = s - c + l)).card : ℤ) =
        (prodPoly (n - s)).coeff l := by
    intro l _
    have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff (s - c + l)) hpoly
    rw [coeff_finset_sum_eq] at hcoeff
    simp only [Polynomial.coeff_X_pow] at hcoeff
    rw [Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hcoeff
    have hboole :
        ∑ τ ∈ extPerm a b, (if s - c + l = transpLen τ then (1 : ℤ) else 0) =
        (((extPerm a b).filter (fun π => transpLen π = s - c + l)).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 2; ext τ; simp [eq_comm]
    rw [hboole] at hcoeff
    exact hcoeff
  have hrew :
      ∑ l ∈ Finset.range (c + 1),
        (((extPerm a b).filter (fun π => transpLen π = s - c + l)).card : ℤ) *
          alpha n s (s - c + l) =
      ∑ l ∈ Finset.range (c + 1),
        (prodPoly (n - s)).coeff l * ∑ j ∈ Finset.range (c + 1 - l), bCoeff (n - s - 1) j := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hcount l hl]
    unfold alpha
    have hsub : s + 1 - (s - c + l) = c + 1 - l := by omega
    rw [hsub]
  rw [hrew]
  exact prodPoly_alpha_sum (n - s) c

/-- **Theorem 2.1 (Total signed mass)**: `∑_{π ∈ S_n} θ_π = (n)_s` for `s ≤ n`. -/
theorem thm_jm_signed_total_mass {n s : ℕ} (hsn : s ≤ n) :
    ∑ π : Perm (Fin n), theta n s π = (n.descFactorial s : ℤ) := by
  -- Fix the canonical input tuple `a₀ : Fin s ↪ Fin n`, `i ↦ ⟨i, ...⟩`.
  let a₀ : Fin s ↪ Fin n := Fin.castLEEmb hsn
  -- Partition `Perm (Fin n)` by the image tuple `b = a₀.trans π.toEmbedding`.
  have hpart :
      ∑ π : Perm (Fin n), theta n s π =
      ∑ b : Fin s ↪ Fin n, ∑ π ∈ extPerm a₀ b, theta n s π := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Perm (Fin n) => a₀.trans π.toEmbedding)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    ext π
    simp only [extPerm, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i
      exact congrArg (fun f : Fin s ↪ Fin n => f i) h
    · intro h
      ext i
      exact congrArg Fin.val (h i)
  rw [hpart]
  have hones : ∑ b : Fin s ↪ Fin n, ∑ π ∈ extPerm a₀ b, theta n s π =
      ∑ _b : Fin s ↪ Fin n, (1 : ℤ) :=
    Finset.sum_congr rfl (fun b _ => thm_jm_signed_exact hsn a₀ b)
  rw [hones, Finset.sum_const, Finset.card_univ, card_fin_embedding]
  simp

/-- **Theorem 2.1 (Exact `s`-wise uniform probability law)**. -/
theorem canonicalLaw_isExact {n s : ℕ} (hsn : s ≤ n) :
    IsExactSignedLaw n s (canonicalLaw n s) := by
  have hpos : (n.descFactorial s : ℝ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le hsn).ne'
  constructor
  · unfold canonicalLaw
    rw [← Finset.sum_div]
    have hsum : ∑ π : Perm (Fin n), (theta n s π : ℝ) = (n.descFactorial s : ℝ) := by
      exact_mod_cast thm_jm_signed_total_mass hsn
    rw [hsum, div_self hpos]
  · intro a b
    unfold canonicalLaw
    rw [← Finset.sum_div]
    have hsum : ∑ π ∈ extPerm a b, (theta n s π : ℝ) = 1 := by
      exact_mod_cast thm_jm_signed_exact hsn a b
    rw [hsum]

/-- Grouping a function of `transpLen π` over `Perm (Fin n)` by length `l`. -/
lemma sum_perm_of_transpLen (n s : ℕ) (f : ℕ → ℤ) :
    ∑ π ∈ ball n s, f (transpLen π) =
      ∑ l ∈ Finset.range (s + 1), (prodPoly n).coeff l * f l := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := ball n s) (t := Finset.range (s + 1))
    (g := transpLen) (fun π hπ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hπ).2))]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hl
  have hset : (ball n s).filter (fun π => transpLen π = l) =
      Finset.univ.filter (fun π : Perm (Fin n) => transpLen π = l) := by
    ext π
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h; exact ⟨by omega, h⟩
  rw [hset]
  calc ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin n) => transpLen π = l), f (transpLen π)
      = ∑ _π ∈ Finset.univ.filter (fun π : Perm (Fin n) => transpLen π = l), f l :=
        Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2])
    _ = ((Finset.univ.filter (fun π : Perm (Fin n) => transpLen π = l)).card : ℤ) * f l := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (prodPoly n).coeff l * f l := by
        rw [card_filter_transpLen_eq_coeff (α := Fin n) l, Fintype.card_fin]

/-- **Theorem 2.1 (Uniform support-size bound)**: `|B_s| ≤ n^(2s)` for `1 ≤ n` and `1 ≤ s`. -/
theorem thm_jm_signed_ball_card_le {n s : ℕ} (hn1 : 1 ≤ n) (hs1 : 1 ≤ s) :
    (ball n s).card ≤ n ^ (2 * s) := by
  have h1 : ((ball n s).card : ℤ) = ∑ l ∈ Finset.range (s + 1), (prodPoly n).coeff l := by
    have := sum_perm_of_transpLen n s (fun _ => (1 : ℤ))
    simpa using this
  have h2 := sum_prodPoly_coeff_le_pow (n := n) hn1 hs1
  rw [← h1] at h2
  exact_mod_cast h2

/-- **Theorem 2.1 (Uniform coefficient-norm bound)**: `∑_π |θ_π| ≤ n^(2s)` for `1 ≤ n` and `1 ≤ s`. -/
theorem thm_jm_signed_norm_le {n s : ℕ} (hn1 : 1 ≤ n) (hs1 : 1 ≤ s) :
    ∑ π : Perm (Fin n), |theta n s π| ≤ (n : ℤ) ^ (2 * s) := by
  have hball : ∑ π : Perm (Fin n), |theta n s π| =
      ∑ π ∈ ball n s, |alpha n s (transpLen π)| := by
    rw [ball, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro π _
    unfold theta
    split_ifs <;> simp
  rw [hball, sum_perm_of_transpLen n s (fun l => |alpha n s l|)]
  exact sum_prodPoly_coeff_mul_abs_alpha_le_pow hn1 hs1

/-! ### Theorem 2.2: Uniqueness on the transposition ball `B_s` -/

/-- Deleting one element (a chosen cycle representative) from every cycle of `π`
produces an acyclic partial injection `(a, b)` of size `d = transpLen π` extended by `π`. -/
lemma exists_acyclic_witness {n : ℕ} (π : Perm (Fin n)) :
    ∃ a b : Fin (transpLen π) ↪ Fin n,
      NoClosedCycle a b ∧ (∀ i, π (a i) = b i) := by
  classical
  let Q := Quotient (sameCycleSetoid π)
  let reps : Finset (Fin n) := Finset.univ.image (fun q : Q => Quotient.out q)
  have hreps_card : reps.card = cycleCount π := by
    rw [Finset.card_image_of_injective]
    · simp [cycleCount, Q]
    · intro q₁ q₂ h
      dsimp at h
      have h1 : Quotient.mk (sameCycleSetoid π) (Quotient.out q₁) = q₁ := Quotient.out_eq q₁
      have h2 : Quotient.mk (sameCycleSetoid π) (Quotient.out q₂) = q₂ := Quotient.out_eq q₂
      rw [← h1, ← h2, h]
  let D : Finset (Fin n) := Finset.univ \ reps
  have hD_card : D.card = transpLen π := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hreps_card]
    simp only [transpLen, Fintype.card_fin]
  let eD : Fin (transpLen π) ≃ {x : Fin n // x ∈ D} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hD_card)).symm
  let a : Fin (transpLen π) ↪ Fin n :=
    eD.toEmbedding.trans (Function.Embedding.subtype _)
  let b : Fin (transpLen π) ↪ Fin n := a.trans π.toEmbedding
  refine ⟨a, b, ?_, fun i => rfl⟩
  -- Prove `NoClosedCycle a b`: any directed cycle stays inside `D`, contradicting `Quotient.out ∈ reps`.
  intro x hcyc
  -- If `Relation.TransGen (partialEdge a b) y z`, then `∃ k ≥ 1`, `(π ^ k) y = z` and
  -- every intermediate point `(π ^ j) y` (`j < k`) lies in `D`.
  have hpath : ∀ y z : Fin n, Relation.TransGen (partialEdge a b) y z →
      ∃ k : ℕ, 1 ≤ k ∧ (π ^ k) y = z ∧ ∀ j < k, (π ^ j) y ∈ D := by
    intro y z h
    induction h with
    | single hstep =>
      rcases hstep with ⟨i, rfl, rfl⟩
      refine ⟨1, le_rfl, by simp [b], fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [a] using (eD i).2
    | @tail u v _ hstep ih =>
      rcases ih with ⟨k, hk1, hku, hmem⟩
      rcases hstep with ⟨i, rfl, rfl⟩
      refine ⟨k + 1, by omega, ?_, fun j hj => ?_⟩
      · rw [pow_succ', Perm.mul_apply, hku]; rfl
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
        · exact hmem j hjlt
        · rw [hku]; simpa [a] using (eD i).2
  rcases hpath x x hcyc with ⟨k, hk1, hkx, hmem⟩
  -- Hence `(π ^ m) x ∈ D` for ALL `m : ℕ` (by reducing `m % k`).
  have hall : ∀ m : ℕ, (π ^ m) x ∈ D := by
    intro m
    have hmod : (π ^ m) x = (π ^ (m % k)) x := by
      have hdiv := Nat.div_add_mod m k
      have hpow_mul : ∀ q : ℕ, (π ^ (k * q)) x = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Perm.mul_apply, hkx, ih]
      conv_lhs => rw [← hdiv, add_comm, pow_add, Perm.mul_apply, hpow_mul (m / k)]
    rw [hmod]
    exact hmem (m % k) (Nat.mod_lt m (by omega))
  -- Now take the cycle representative `r = Quotient.out ⟦x⟧`:
  let r : Fin n := Quotient.out (Quotient.mk (sameCycleSetoid π) x)
  have hsc : π.SameCycle x r :=
    SameCycle.symm (Quotient.exact (Quotient.out_eq (Quotient.mk (sameCycleSetoid π) x)))
  rw [sameCycle_iff_exists_nat_pow] at hsc
  rcases hsc with ⟨m, hm⟩
  have hrD : r ∈ D := hm ▸ hall m
  have hrReps : r ∈ reps := Finset.mem_image.mpr ⟨Quotient.mk (sameCycleSetoid π) x, Finset.mem_univ _, rfl⟩
  exact (Finset.mem_sdiff.mp hrD).2 hrReps

/-- Extending the acyclic witness of size `d = transpLen π ≤ s` to an `s`-tuple witness `(a', b')`. -/
lemma exists_triangular_witness {n s : ℕ} (hsn : s ≤ n) (π : Perm (Fin n)) (hπ : transpLen π ≤ s) :
    ∃ a b : Fin s ↪ Fin n,
      π ∈ extPerm a b ∧
      ∀ τ ∈ extPerm a b, transpLen π ≤ transpLen τ ∧ (transpLen τ = transpLen π → τ = π) := by
  classical
  obtain ⟨a₀, b₀, hnc, hab₀⟩ := exists_acyclic_witness π
  let d := transpLen π
  let S₀ : Finset (Fin n) := Finset.univ.image a₀
  have hS₀_card : S₀.card = d := by
    rw [Finset.card_image_of_injective _ a₀.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ S₀).card = n - d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS₀_card]
  have hle : s - d ≤ (Finset.univ \ S₀).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  let eT : Fin (s - d) ≃ {x : Fin n // x ∈ T} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hTcard)).symm
  -- Combine `a₀ : Fin d ↪ Fin n` and `eT : Fin (s - d) ↪ T ⊆ S₀ᶜ` into `a : Fin s ↪ Fin n`.
  have hds : d + (s - d) = s := Nat.add_sub_of_le hπ
  let f : Fin (d + (s - d)) → Fin n :=
    Fin.addCases (fun i => a₀ i) (fun j => (eT j).1)
  have hf_inj : Function.Injective f := by
    intro x y
    refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) x
    · refine Fin.addCases (fun i₂ hxy => ?_) (fun j₂ hxy => ?_) y
      · simp only [f, Fin.addCases_left] at hxy
        exact congrArg (Fin.castAdd _) (a₀.injective hxy)
      · simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy
        exfalso
        have hmemS : a₀ i₁ ∈ S₀ := Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩
        have hmemT : (eT j₂).1 ∈ Finset.univ \ S₀ := hTsub (eT j₂).2
        rw [← hxy] at hmemT
        exact (Finset.mem_sdiff.mp hmemT).2 hmemS
    · refine Fin.addCases (fun i₂ hxy => ?_) (fun j₂ hxy => ?_) y
      · simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy
        exfalso
        have hmemS : a₀ i₂ ∈ S₀ := Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩
        have hmemT : (eT j₁).1 ∈ Finset.univ \ S₀ := hTsub (eT j₁).2
        rw [hxy] at hmemT
        exact (Finset.mem_sdiff.mp hmemT).2 hmemS
      · simp only [f, Fin.addCases_right] at hxy
        exact congrArg (Fin.natAdd _) (eT.injective (Subtype.ext hxy))
  let a : Fin s ↪ Fin n :=
    (finCongr hds.symm).toEmbedding.trans ⟨f, hf_inj⟩
  let b : Fin s ↪ Fin n := a.trans π.toEmbedding
  have hπ_mem : π ∈ extPerm a b := by
    rw [extPerm, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun i => rfl⟩
  have hsub_ext : ∀ τ ∈ extPerm a b, τ ∈ extPerm a₀ b₀ := by
    intro τ hτ
    rw [extPerm, Finset.mem_filter] at hτ ⊢
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    have hi := hτ.2 (finCongr hds (Fin.castAdd (s - d) i))
    have hcomp : a (finCongr hds (Fin.castAdd (s - d) i)) = a₀ i := by
      change f (finCongr hds.symm (finCongr hds (Fin.castAdd (s - d) i))) = a₀ i
      have hcc : finCongr hds.symm (finCongr hds (Fin.castAdd (s - d) i)) =
          Fin.castAdd (s - d) i := by
        ext; simp
      rw [hcc]
      exact Fin.addCases_left i
    have hcompb : b (finCongr hds (Fin.castAdd (s - d) i)) = b₀ i := by
      change π (a (finCongr hds (Fin.castAdd (s - d) i))) = b₀ i
      rw [hcomp]
      exact hab₀ i
    rw [hcomp, hcompb] at hi
    exact hi
  obtain ⟨hge, huniq_card⟩ := extPerm_noClosedCycle_ge a₀ b₀ hnc
  refine ⟨a, b, hπ_mem, fun τ hτ => ?_⟩
  have hτ₀ : τ ∈ extPerm a₀ b₀ := hsub_ext τ hτ
  have hπ₀ : π ∈ extPerm a₀ b₀ := hsub_ext π hπ_mem
  refine ⟨hge τ hτ₀, fun heq => ?_⟩
  have hmem_τ : τ ∈ (extPerm a₀ b₀).filter (fun σ => transpLen σ = d) :=
    Finset.mem_filter.mpr ⟨hτ₀, heq⟩
  have hmem_π : π ∈ (extPerm a₀ b₀).filter (fun σ => transpLen σ = d) :=
    Finset.mem_filter.mpr ⟨hπ₀, rfl⟩
  rcases Finset.card_eq_one.mp huniq_card with ⟨σ₀, hσ₀⟩
  rw [hσ₀, Finset.mem_singleton] at hmem_τ hmem_π
  exact hmem_τ.trans hmem_π.symm

/-- **Theorem 2.2 (Uniqueness on `B_s`)**:
`canonicalLaw n s` is the unique real-valued exact signed `s`-wise uniform probability law
supported on `B_s = {π : ℓ(π) ≤ s}`. No centrality or rationality assumption is needed. -/
theorem thm_jm_unique {n s : ℕ} (hsn : s ≤ n) (μ : Perm (Fin n) → ℝ)
    (hμ : IsExactSignedLaw n s μ)
    (hsupp : ∀ π : Perm (Fin n), s < transpLen π → μ π = 0) :
    μ = canonicalLaw n s := by
  have hcanon := canonicalLaw_isExact hsn
  -- Prove `μ π = canonicalLaw n s π` by strong induction on `k = s - transpLen π`.
  have hmain : ∀ k : ℕ, ∀ π : Perm (Fin n), transpLen π ≤ s → s - transpLen π = k →
      μ π = canonicalLaw n s π := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro π hπle hk
      obtain ⟨a, b, hπ_ext, htri⟩ := exists_triangular_witness hsn π hπle
      have hdiff : ∑ τ ∈ extPerm a b, (μ τ - canonicalLaw n s τ) = 0 := by
        rw [Finset.sum_sub_distrib, hμ.2 a b, hcanon.2 a b, sub_self]
      rw [← Finset.add_sum_erase _ _ hπ_ext] at hdiff
      have hrest : ∑ τ ∈ (extPerm a b).erase π, (μ τ - canonicalLaw n s τ) = 0 := by
        apply Finset.sum_eq_zero
        intro τ hτ
        have hne : τ ≠ π := (Finset.mem_erase.mp hτ).1
        have hmem : τ ∈ extPerm a b := (Finset.mem_erase.mp hτ).2
        obtain ⟨hge, huniq⟩ := htri τ hmem
        have hgt : transpLen π < transpLen τ :=
          lt_of_le_of_ne hge (fun h => hne (huniq h.symm))
        by_cases hτs : transpLen τ ≤ s
        · have heq := ih (s - transpLen τ) (by omega) τ hτs rfl
          linarith
        · have hτgt : s < transpLen τ := Nat.lt_of_not_ge hτs
          rw [hsupp τ hτgt]
          have hc0 : canonicalLaw n s τ = 0 := by
            simp [canonicalLaw, theta_eq_zero_of_gt hτgt]
          rw [hc0, sub_self]
      linarith
  ext π
  by_cases hπ : transpLen π ≤ s
  · exact hmain (s - transpLen π) π hπ rfl
  · have hgt : s < transpLen π := Nat.lt_of_not_ge hπ
    rw [hsupp π hgt]
    simp [canonicalLaw, theta_eq_zero_of_gt hgt]

/-- **Theorem 2.2 (Full support on `B_s` for `n ≥ s + 3`)**. -/
theorem thm_jm_full_support {n s : ℕ} (hns : s + 3 ≤ n) {π : Perm (Fin n)} (hπ : transpLen π ≤ s) :
    theta n s π ≠ 0 ∧ canonicalLaw n s π ≠ 0 := by
  have hθ : theta n s π ≠ 0 := by
    rw [theta, if_pos hπ]
    exact alpha_ne_zero hns hπ
  refine ⟨hθ, ?_⟩
  unfold canonicalLaw
  apply div_ne_zero
  · exact_mod_cast hθ
  · exact_mod_cast (descFactorial_pos_of_le (by omega : s ≤ n)).ne'

/-! ### Theorem 2.3: Exact total variation -/

/-- **Theorem 2.3 (Exact integer norm for `s ≤ n - 2`)**:
`∑_{π ∈ S_n} |θ_π| = (n)_s * C(n - 2, s)`. -/
theorem thm_jm_exact_int_norm {n s : ℕ} (hns : s + 2 ≤ n) :
    ∑ π : Perm (Fin n), |theta n s π| =
      (n.descFactorial s : ℤ) * ((n - 2).choose s : ℤ) := by
  have hball : ∑ π : Perm (Fin n), |theta n s π| =
      ∑ π ∈ ball n s, |alpha n s (transpLen π)| := by
    rw [ball, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro π _
    unfold theta
    split_ifs <;> simp
  rw [hball, sum_perm_of_transpLen n s (fun l => |alpha n s l|)]
  exact sum_prodPoly_mul_abs_alpha_eq hns

/-- **Theorem 2.3 (Exact normalized total variation for `s ≤ n - 2`)**:
`∑_{π ∈ S_n} |canonicalLaw n s π| = C(n - 2, s)`. -/
theorem thm_jm_exact_tv {n s : ℕ} (hns : s + 2 ≤ n) :
    ∑ π : Perm (Fin n), |canonicalLaw n s π| = ((n - 2).choose s : ℝ) := by
  have hpos : (0 : ℝ) < (n.descFactorial s : ℝ) := by
    exact_mod_cast descFactorial_pos_of_le (by omega : s ≤ n)
  have hstep :
      ∑ π : Perm (Fin n), |canonicalLaw n s π| =
      (∑ π : Perm (Fin n), |(theta n s π : ℝ)|) / (n.descFactorial s : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro π _
    unfold canonicalLaw
    rw [abs_div, abs_of_pos hpos]
  rw [hstep]
  have hint : ∑ π : Perm (Fin n), |(theta n s π : ℝ)| =
      ((n.descFactorial s : ℝ) * ((n - 2).choose s : ℝ)) := by
    have h := thm_jm_exact_int_norm hns
    have hcast : (∑ π : Perm (Fin n), (|theta n s π| : ℝ)) =
        ((n.descFactorial s : ℝ) * ((n - 2).choose s : ℝ)) := by
      exact_mod_cast h
    simpa only [Int.cast_abs] using hcast
  rw [hint, mul_div_cancel_left₀ _ hpos.ne']

/-- **Theorem 2.3 (Upper endpoints `s ≥ n - 1`)**:
When `n - 1 ≤ s ≤ n` and `1 ≤ n`, `θ_π = 1` for every `π ∈ S_n` and `‖Θ_{n,s} / (n)_s‖₁ = 1`. -/
theorem thm_jm_top_endpoints {n s : ℕ} (hn1 : 1 ≤ n) (hlo : n - 1 ≤ s) (hhi : s ≤ n) :
    (∀ π : Perm (Fin n), theta n s π = 1) ∧
    ∑ π : Perm (Fin n), |canonicalLaw n s π| = 1 := by
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hall : ∀ π : Perm (Fin n), theta n s π = 1 := by
    intro π
    have hle : transpLen π ≤ s :=
      le_trans (by simpa using transpLen_le_card_sub_one π) hlo
    rw [theta, if_pos hle]
    exact alpha_eq_one_of_ge hlo hle
  refine ⟨hall, ?_⟩
  have hpos : (0 : ℝ) < (n.descFactorial s : ℝ) := by
    exact_mod_cast descFactorial_pos_of_le hhi
  have habs : ∀ π : Perm (Fin n), |canonicalLaw n s π| = canonicalLaw n s π := by
    intro π
    unfold canonicalLaw
    rw [hall π]
    exact abs_of_pos (div_pos one_pos hpos)
  rw [Finset.sum_congr rfl (fun π _ => habs π)]
  exact (canonicalLaw_isExact hhi).1

/-! ### Theorem 2.4: Sharp denominator and support radii -/

/-- **Theorem 2.4 (Part 1: Least common denominator is `(n)_s`)**:
If `D : ℕ` clears the denominators of an exact signed `s`-wise uniform law `μ` (`s ≤ n`),
then `(n)_s ∣ D`. Moreover, `canonicalLaw n s` attains denominator `(n)_s`. -/
theorem thm_jm_sharp_denominator {n s : ℕ} (hsn : s ≤ n) (μ : Perm (Fin n) → ℝ)
    (hμ : IsExactSignedLaw n s μ) (D : ℕ)
    (hD : ∀ π : Perm (Fin n), ∃ z : ℤ, (D : ℝ) * μ π = z) :
    n.descFactorial s ∣ D := by
  classical
  choose z hz using hD
  let a₀ : Fin s ↪ Fin n := Fin.castLEEmb hsn
  have hsum_real : ∑ π ∈ extPerm a₀ a₀, (D : ℝ) * μ π = (D : ℝ) / (n.descFactorial s : ℝ) := by
    rw [← Finset.mul_sum, hμ.2 a₀ a₀, mul_one_div]
  have hsum_int : ∑ π ∈ extPerm a₀ a₀, (D : ℝ) * μ π = ((∑ π ∈ extPerm a₀ a₀, z π : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl (fun π _ => hz π)
  have hpos : (n.descFactorial s : ℝ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le hsn).ne'
  have heq_real : (D : ℝ) = ((∑ π ∈ extPerm a₀ a₀, z π : ℤ) : ℝ) * (n.descFactorial s : ℝ) := by
    rw [hsum_int] at hsum_real
    exact (div_eq_iff hpos).mp hsum_real.symm
  have heq_int : (D : ℤ) = (∑ π ∈ extPerm a₀ a₀, z π) * (n.descFactorial s : ℤ) := by
    exact_mod_cast heq_real
  have hdvd_int : (n.descFactorial s : ℤ) ∣ (D : ℤ) := ⟨∑ π ∈ extPerm a₀ a₀, z π, by linarith⟩
  exact_mod_cast hdvd_int

/-- Embedding `Fin s ↪ Fin n` from an injective function into `ℕ` with bounded values. -/
def mkEmb {n s : ℕ} (g : Fin s → ℕ) (hlt : ∀ i, g i < n)
    (hinj : ∀ i j, g i = g j → i = j) : Fin s ↪ Fin n :=
  ⟨fun i => ⟨g i, hlt i⟩, fun i j h => hinj i j (congrArg Fin.val h)⟩

lemma mkEmb_val {n s : ℕ} (g : Fin s → ℕ) (hlt : ∀ i, g i < n)
    (hinj : ∀ i j, g i = g j → i = j) (i : Fin s) :
    (mkEmb (n := n) g hlt hinj i).val = g i := rfl

/-- Standard `n`-cycle `x ↦ x + 1 (mod n)` on `Fin n` (for `n ≥ 1`), used for the `s = n` endpoint. -/
def stdCycle (n : ℕ) [NeZero n] : Perm (Fin n) :=
  Equiv.addRight (1 : Fin n)

lemma stdCycle_val (n : ℕ) [NeZero n] (x : Fin n) :
    (stdCycle n x).val = (x.val + 1) % n := by
  change (x + 1 : Fin n).val = _
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 % n := rfl
  rw [h1, Nat.add_mod_mod]

lemma stdCycle_pow_val (n : ℕ) [NeZero n] (x : Fin n) (k : ℕ) :
    ((stdCycle n ^ k) x).val = (x.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, stdCycle_val, ih, Nat.mod_add_mod, Nat.add_assoc]

lemma stdCycle_cycleCount (n : ℕ) [NeZero n] : cycleCount (stdCycle n) = 1 := by
  classical
  unfold cycleCount
  have hsub : Subsingleton (Quotient (sameCycleSetoid (stdCycle n))) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    rcases Quotient.exists_rep q₁ with ⟨x, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨y, rfl⟩
    apply Quotient.sound
    have hx := x.isLt
    have hy := y.isLt
    refine ⟨((y.val + (n - x.val) : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Fin.ext
    rw [stdCycle_pow_val]
    have h : x.val + (y.val + (n - x.val)) = y.val + n := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  rw [Fintype.card_eq_one_iff]
  exact ⟨Quotient.mk (sameCycleSetoid (stdCycle n)) (0 : Fin n), fun q => hsub.elim _ _⟩

lemma stdCycle_transpLen (n : ℕ) [NeZero n] : transpLen (stdCycle n) = n - 1 := by
  unfold transpLen
  rw [Fintype.card_fin, stdCycle_cycleCount n]

lemma stdCycle_card_support {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    (stdCycle n).support.card = n := by
  have hall : (stdCycle n).support = Finset.univ := by
    ext x
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    have hv := congrArg Fin.val h
    rw [stdCycle_val] at hv
    have hx := x.isLt
    rcases Nat.lt_or_ge (x.val + 1) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : x.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv
      omega
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 2.4 (Part 2: Least maximum transposition length is `min(s, n - 1)`)**:
Every exact signed `s`-wise uniform law (`1 ≤ s ≤ n`) has some permutation in its support
with `transpLen π ≥ min s (n - 1)`, and `canonicalLaw n s` has all support at `≤ min s (n - 1)`. -/
theorem thm_jm_sharp_transp_radius {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (μ : Perm (Fin n) → ℝ) (hμ : IsExactSignedLaw n s μ) :
    (∃ π : Perm (Fin n), μ π ≠ 0 ∧ min s (n - 1) ≤ transpLen π) ∧
    (∀ π : Perm (Fin n), canonicalLaw n s π ≠ 0 → transpLen π ≤ min s (n - 1)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : NeZero n := ⟨by omega⟩
  constructor
  · rcases Nat.lt_or_eq_of_le hsn with hlt | heq
    · -- `s < n`: prescribe the path `i ↦ i + 1` for `i : Fin s`!
      obtain ⟨a, ha⟩ : ∃ a : Fin s ↪ Fin n, ∀ i : Fin s, (a i).val = i.val :=
        ⟨mkEmb (fun i => i.val) (fun i => by have := i.isLt; omega)
          (fun i j h => Fin.ext h), fun i => rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin s ↪ Fin n, ∀ i : Fin s, (b i).val = i.val + 1 :=
        ⟨mkEmb (fun i => i.val + 1) (fun i => by have := i.isLt; omega)
          (fun i j h => Fin.ext (by simpa using h)), fun i => rfl⟩
      have hnc : NoClosedCycle a b := by
        -- Every edge strictly increases `.val`, so no closed cycle is possible!
        have hinc : ∀ x y : Fin n, Relation.TransGen (partialEdge a b) x y → x.val < y.val := by
          intro x y h
          induction h with
          | single hs =>
            rcases hs with ⟨i, rfl, rfl⟩
            have := ha i; have := hb i; omega
          | tail _ hs ih =>
            rcases hs with ⟨i, rfl, rfl⟩
            have := ha i; have := hb i; omega
        intro x hx
        exact lt_irrefl x.val (hinc x x hx)
      have hne0 : ∑ π ∈ extPerm a b, μ π ≠ 0 := by
        rw [hμ.2 a b]
        exact one_div_ne_zero (by exact_mod_cast (descFactorial_pos_of_le hsn).ne')
      obtain ⟨π, hπ_ext, hπ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have hge := (extPerm_noClosedCycle_ge a b hnc).1 π hπ_ext
      exact ⟨π, hπ_ne, le_trans (min_le_left _ _) hge⟩
    · -- `s = n`: `extPerm` for `stdCycle n` is the singleton `{stdCycle n}`!
      subst heq
      let a : Fin s ↪ Fin s := Function.Embedding.refl _
      let b : Fin s ↪ Fin s := (stdCycle s).toEmbedding
      have hsing : extPerm a b = {stdCycle s} := by
        ext π
        simp only [extPerm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Equiv.ext (fun i => h i)
        · rintro rfl i; rfl
      have hne0 : μ (stdCycle s) ≠ 0 := by
        have h := hμ.2 a b
        rw [hsing, Finset.sum_singleton] at h
        rw [h]
        exact one_div_ne_zero (by exact_mod_cast (descFactorial_pos_of_le le_rfl).ne')
      exact ⟨stdCycle s, hne0, by rw [stdCycle_transpLen s]; exact min_le_right _ _⟩
  · intro π hπ
    have hθ : theta n s π ≠ 0 := by
      intro hz; apply hπ; simp [canonicalLaw, hz]
    exact le_min (transpLen_le_of_theta_ne_zero hθ) (by simpa using transpLen_le_card_sub_one π)

/-- **Theorem 2.4 (Part 3: Least maximum moved points is `min(2s, n)` for `n ≥ 2`)**:
Every exact signed `s`-wise uniform law (`1 ≤ s ≤ n`, `2 ≤ n`) has some permutation in its
support moving at least `min (2 * s) n` points, and `canonicalLaw n s` moves at most `min (2 * s) n`. -/
theorem thm_jm_sharp_moved_radius {n s : ℕ} (hn2 : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (μ : Perm (Fin n) → ℝ) (hμ : IsExactSignedLaw n s μ) :
    (∃ π : Perm (Fin n), μ π ≠ 0 ∧ min (2 * s) n ≤ π.support.card) ∧
    (∀ π : Perm (Fin n), canonicalLaw n s π ≠ 0 → π.support.card ≤ min (2 * s) n) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · rcases le_or_gt (2 * s) n with h2s | h2s
    · -- Case 1: `2s ≤ n`. Prescribe `s` disjoint edges `2i ↦ 2i + 1`.
      obtain ⟨a, ha⟩ : ∃ a : Fin s ↪ Fin n, ∀ k (hk : k < s), (a ⟨k, hk⟩).val = 2 * k :=
        ⟨mkEmb (fun i => 2 * i.val) (fun i => by have := i.isLt; omega)
          (fun i j h => Fin.ext (by simp at h; omega)), fun k hk => rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin s ↪ Fin n, ∀ k (hk : k < s), (b ⟨k, hk⟩).val = 2 * k + 1 :=
        ⟨mkEmb (fun i => 2 * i.val + 1) (fun i => by have := i.isLt; omega)
          (fun i j h => Fin.ext (by simp at h; omega)), fun k hk => rfl⟩
      have hne0 : ∑ π ∈ extPerm a b, μ π ≠ 0 := by
        rw [hμ.2 a b]
        exact one_div_ne_zero (by exact_mod_cast (descFactorial_pos_of_le hsn).ne')
      obtain ⟨π, hπ_ext, hπ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have hπ_map := (Finset.mem_filter.mp hπ_ext).2
      -- Every `x : Fin n` with `x.val < 2 * s` moves under `π`!
      let M : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < 2 * s)
      have hM_sub : M ⊆ π.support := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Perm.mem_support]
        rcases Nat.even_or_odd x.val with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hks : k < s := by omega
          have hax : a ⟨k, hks⟩ = x := Fin.ext (by rw [ha k hks]; omega)
          intro hfix
          have h1 : b ⟨k, hks⟩ = x := by rw [← hπ_map ⟨k, hks⟩, hax, hfix]
          have h2 := congrArg Fin.val h1
          rw [hb k hks] at h2; omega
        · have hks : k < s := by omega
          have hbx : b ⟨k, hks⟩ = x := Fin.ext (by rw [hb k hks]; omega)
          intro hfix
          have h1 : π (a ⟨k, hks⟩) = π (b ⟨k, hks⟩) := by rw [hπ_map ⟨k, hks⟩, hbx, hfix]
          have h2 := congrArg Fin.val (π.injective h1)
          rw [ha k hks, hb k hks] at h2; omega
      have hM_card : M.card = 2 * s := by
        have hbij : M.card = (Finset.range (2 * s)).card := by
          refine Finset.card_bij (fun x _ => x.val)
            (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
            (fun x₁ _ x₂ _ h => Fin.ext h)
            (fun y hy => ⟨⟨y, by have := Finset.mem_range.mp hy; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hy⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      refine ⟨π, hπ_ne, ?_⟩
      rw [min_eq_left h2s, ← hM_card]
      exact Finset.card_le_card hM_sub
    · rcases Nat.lt_or_eq_of_le hsn with hlt | heq
      · -- Case 2: `s < n < 2s`. Explicit union of `n - s` nonempty paths covering all `n` labels!
        obtain ⟨r, hr⟩ : ∃ r : ℕ, r = n - s - 1 := ⟨_, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a : Fin s ↪ Fin n, ∀ k (hk : k < s),
            (a ⟨k, hk⟩).val = if k < r then 2 * k else r + k :=
          ⟨mkEmb (fun i => if i.val < r then 2 * i.val else r + i.val)
            (fun i => by have := i.isLt; split_ifs <;> omega)
            (fun i j h => Fin.ext (by
              try dsimp only at h
              split_ifs at h <;> omega)), fun k hk => rfl⟩
        obtain ⟨b, hb⟩ : ∃ b : Fin s ↪ Fin n, ∀ k (hk : k < s),
            (b ⟨k, hk⟩).val = (if k < r then 2 * k else r + k) + 1 :=
          ⟨mkEmb (fun i => (if i.val < r then 2 * i.val else r + i.val) + 1)
            (fun i => by have := i.isLt; split_ifs <;> omega)
            (fun i j h => Fin.ext (by
              try dsimp only at h
              split_ifs at h <;> omega)), fun k hk => rfl⟩
        have ha1 : ∀ k (hk : k < s), k < r → (a ⟨k, hk⟩).val = 2 * k :=
          fun k hk h => by rw [ha k hk, if_pos h]
        have ha2 : ∀ k (hk : k < s), ¬ k < r → (a ⟨k, hk⟩).val = r + k :=
          fun k hk h => by rw [ha k hk, if_neg h]
        have hb1 : ∀ k (hk : k < s), k < r → (b ⟨k, hk⟩).val = 2 * k + 1 :=
          fun k hk h => by rw [hb k hk, if_pos h]
        have hb2 : ∀ k (hk : k < s), ¬ k < r → (b ⟨k, hk⟩).val = r + k + 1 :=
          fun k hk h => by rw [hb k hk, if_neg h]
        have hne0 : ∑ π ∈ extPerm a b, μ π ≠ 0 := by
          rw [hμ.2 a b]
          exact one_div_ne_zero (by exact_mod_cast (descFactorial_pos_of_le hsn).ne')
        obtain ⟨π, hπ_ext, hπ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
        have hπ_map := (Finset.mem_filter.mp hπ_ext).2
        have hall : π.support = Finset.univ := by
          ext x
          simp only [Perm.mem_support, Finset.mem_univ, iff_true]
          have hx := x.isLt
          by_cases hx2r : x.val < 2 * r
          · rcases Nat.even_or_odd x.val with ⟨k, hk⟩ | ⟨k, hk⟩
            · have hks : k < s := by omega
              have hkr : k < r := by omega
              have hax : a ⟨k, hks⟩ = x := Fin.ext (by rw [ha1 k hks hkr]; omega)
              intro hfix
              have h1 : b ⟨k, hks⟩ = x := by rw [← hπ_map ⟨k, hks⟩, hax, hfix]
              have h2 := congrArg Fin.val h1
              rw [hb1 k hks hkr] at h2; omega
            · have hks : k < s := by omega
              have hkr : k < r := by omega
              have hbx : b ⟨k, hks⟩ = x := Fin.ext (by rw [hb1 k hks hkr]; omega)
              intro hfix
              have h1 : π (a ⟨k, hks⟩) = π (b ⟨k, hks⟩) := by rw [hπ_map ⟨k, hks⟩, hbx, hfix]
              have h2 := congrArg Fin.val (π.injective h1)
              rw [ha1 k hks hkr, hb1 k hks hkr] at h2; omega
          · by_cases hxtop : x.val < n - 1
            · have hks : x.val - r < s := by omega
              have hkr : ¬ (x.val - r < r) := by omega
              have hax : a ⟨x.val - r, hks⟩ = x := Fin.ext (by rw [ha2 _ hks hkr]; omega)
              intro hfix
              have h1 : b ⟨x.val - r, hks⟩ = x := by rw [← hπ_map ⟨x.val - r, hks⟩, hax, hfix]
              have h2 := congrArg Fin.val h1
              rw [hb2 _ hks hkr] at h2; omega
            · have hs1' : s - 1 < s := by omega
              have hkr : ¬ (s - 1 < r) := by omega
              have hbx : b ⟨s - 1, hs1'⟩ = x := Fin.ext (by rw [hb2 _ hs1' hkr]; omega)
              intro hfix
              have h1 : π (a ⟨s - 1, hs1'⟩) = π (b ⟨s - 1, hs1'⟩) := by
                rw [hπ_map ⟨s - 1, hs1'⟩, hbx, hfix]
              have h2 := congrArg Fin.val (π.injective h1)
              rw [ha2 _ hs1' hkr, hb2 _ hs1' hkr] at h2; omega
        refine ⟨π, hπ_ne, ?_⟩
        rw [hall, Finset.card_univ, Fintype.card_fin]
        exact min_le_right _ _
      · -- Case 3: `s = n`, `n ≥ 2`. The `n`-cycle `stdCycle n` is forced into the support!
        subst heq
        let a : Fin s ↪ Fin s := Function.Embedding.refl _
        let b : Fin s ↪ Fin s := (stdCycle s).toEmbedding
        have hsing : extPerm a b = {stdCycle s} := by
          ext π
          simp only [extPerm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Equiv.ext (fun i => h i)
          · rintro rfl i; rfl
        have hne0 : μ (stdCycle s) ≠ 0 := by
          have h := hμ.2 a b
          rw [hsing, Finset.sum_singleton] at h
          rw [h]
          exact one_div_ne_zero (by exact_mod_cast (descFactorial_pos_of_le le_rfl).ne')
        refine ⟨stdCycle s, hne0, ?_⟩
        rw [stdCycle_card_support hn2]
        exact min_le_right _ _
  · intro π hπ
    have hθ : theta n s π ≠ 0 := by
      intro hz; apply hπ; simp [canonicalLaw, hz]
    exact le_min (card_support_le_of_theta_ne_zero hθ) (by
      simpa using Finset.card_le_univ π.support)

end CanonicalSigned
