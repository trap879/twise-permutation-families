import TWisePerm.Setting
import CanonicalSigned.SignedDesign
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The space `W_t` of `t`-local functions on `S_n` and its orthonormal coordinates

`W_t` is the span of the mapping indicators `π ↦ 1[π(a) = b]`, `a, b ∈ Ω_t`, inside
`EuclideanSpace ℝ (Perm (Fin n))`. An orthonormal basis of it, rescaled by `√(n!)`, gives the
`KData` used by the abstract framework.
-/

namespace TWisePerm

open Finset Equiv CanonicalSigned

/-- The mapping indicator `π ↦ 1[π(a i) = b i for all i]`. -/
noncomputable def ind {n s : ℕ} (a b : Fin s ↪ Fin n) (π : Perm (Fin n)) : ℝ :=
  if ∀ i, π (a i) = b i then 1 else 0

/-- Real functions on `S_n` with the (unnormalized) Euclidean inner product. -/
abbrev PV (n : ℕ) := EuclideanSpace ℝ (Perm (Fin n))

/-- The mapping indicators as vectors. -/
noncomputable def indV {n t : ℕ} (p : (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) : PV n :=
  WithLp.toLp 2 (ind p.1 p.2)

/-- `W_t`: the span of the `t`-tuple mapping indicators. -/
noncomputable def Wt (n t : ℕ) : Submodule ℝ (PV n) :=
  Submodule.span ℝ (Set.range (indV (n := n) (t := t)))

/-- `r = dim W_t`. -/
noncomputable def rt (n t : ℕ) : ℕ := Module.finrank ℝ (Wt n t)

/-- A fixed orthonormal basis of `W_t`. -/
noncomputable def obasis (n t : ℕ) : OrthonormalBasis (Fin (rt n t)) ℝ (Wt n t) :=
  stdOrthonormalBasis ℝ (Wt n t)

/-- Orthonormal coordinates for the uniform average: `e_i = √(n!) · b_i`. -/
noncomputable def ecoord (n t : ℕ) (i : Fin (rt n t)) (π : Perm (Fin n)) : ℝ :=
  Real.sqrt (Fintype.card (Perm (Fin n))) * ((obasis n t i : PV n) π)

open scoped RealInnerProductSpace

lemma PV_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PV n) (π : Perm (Fin n)) :
    (∑ i ∈ s, f i) π = ∑ i ∈ s, f i π := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma card_perm_pos (n : ℕ) : (0 : ℝ) < Fintype.card (Perm (Fin n)) := by
  exact_mod_cast Fintype.card_pos

lemma sqrt_card_mul_self (n : ℕ) :
    Real.sqrt (Fintype.card (Perm (Fin n))) * Real.sqrt (Fintype.card (Perm (Fin n))) =
      Fintype.card (Perm (Fin n)) :=
  Real.mul_self_sqrt (Nat.cast_nonneg _)

lemma sum_mul_obasis (n t : ℕ) (i j : Fin (rt n t)) :
    ∑ π, (obasis n t i : PV n) π * (obasis n t j : PV n) π = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (obasis n t).orthonormal i j
  rw [← h, Submodule.coe_inner, PiLp.inner_apply]
  simp [mul_comm]

/-- Elements of `W_t` are combinations of the coordinates. -/
lemma mem_comb {n t : ℕ} (v : PV n) (hv : v ∈ Wt n t) :
    ∃ c : Fin (rt n t) → ℝ, ∀ π, v π = ∑ i, c i * ecoord n t i π := by
  have hN : 0 < Real.sqrt (Fintype.card (Perm (Fin n))) := Real.sqrt_pos.mpr (card_perm_pos n)
  refine ⟨fun i => ⟪obasis n t i, (⟨v, hv⟩ : Wt n t)⟫ /
    Real.sqrt (Fintype.card (Perm (Fin n))), fun π => ?_⟩
  have h := congrArg (fun w : Wt n t => (w : PV n) π) ((obasis n t).sum_repr' ⟨v, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, PV_sum_apply, PiLp.smul_apply, smul_eq_mul] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ecoord]
  field_simp

private noncomputable def shiftL {n : ℕ} (y : Perm (Fin n)) : PV n ≃ₗᵢ[ℝ] PV n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft y)

private lemma shiftL_apply {n : ℕ} (y : Perm (Fin n)) (v : PV n) (π : Perm (Fin n)) :
    shiftL y v π = v (y⁻¹ * π) := by
  simp [shiftL, Equiv.piCongrLeft']

private lemma shiftL_indV {n t : ℕ} (y : Perm (Fin n))
    (p : (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) :
    shiftL y (indV p) = indV (p.1, p.2.trans y.toEmbedding) := by
  apply PiLp.ext
  intro π
  rw [shiftL_apply]
  simp only [indV, PiLp.toLp_apply, ind, Perm.mul_apply, Perm.inv_eq_iff_eq,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply]

private lemma Wt_map_shift {n t : ℕ} (y : Perm (Fin n)) :
    (Wt n t).map ((shiftL y).toLinearEquiv : PV n →ₗ[ℝ] PV n) = Wt n t := by
  rw [Wt, Submodule.map_span, ← Set.range_comp]
  congr 1
  have hcomp : ((shiftL y).toLinearEquiv : PV n →ₗ[ℝ] PV n) ∘ indV (n := n) (t := t) =
      indV ∘ (fun p => (p.1, p.2.trans y.toEmbedding)) := by
    funext p
    exact shiftL_indV y p
  rw [hcomp]
  apply Function.Surjective.range_comp
  rintro ⟨a, b⟩
  refine ⟨(a, b.trans (y⁻¹).toEmbedding), ?_⟩
  ext i <;> simp

private lemma starProjection_congr {n : ℕ} {K₁ K₂ : Submodule ℝ (PV n)} (h : K₁ = K₂)
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (x : PV n) :
    K₁.starProjection x = K₂.starProjection x := by
  subst h
  rfl

private lemma norm_proj_shift {n t : ℕ} (y π : Perm (Fin n)) :
    ‖(Wt n t).starProjection (EuclideanSpace.single (y * π) (1 : ℝ))‖ =
      ‖(Wt n t).starProjection (EuclideanSpace.single π (1 : ℝ))‖ := by
  have h1 : EuclideanSpace.single (y * π) (1 : ℝ) = shiftL y (EuclideanSpace.single π 1) := by
    simp [shiftL]
  have h2 := Submodule.starProjection_map_apply (shiftL y) (Wt n t)
    (shiftL y (EuclideanSpace.single π 1))
  rw [starProjection_congr (Wt_map_shift y)] at h2
  rw [h1, h2, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]

private lemma sum_sq_obasis {n t : ℕ} (π : Perm (Fin n)) :
    ∑ i, ((obasis n t i : PV n) π) ^ 2 =
      ‖(Wt n t).starProjection (EuclideanSpace.single π (1 : ℝ))‖ ^ 2 := by
  have h : ∀ i, (obasis n t i : PV n) π =
      ⟪obasis n t i, (Wt n t).orthogonalProjectionOnto (EuclideanSpace.single π (1 : ℝ))⟫ := by
    intro i
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      EuclideanSpace.inner_single_right]
    simp
  simp_rw [h, OrthonormalBasis.sum_sq_inner_right]
  rw [Submodule.starProjection_apply, Submodule.norm_coe]

lemma sum_ind_eq_one {n t : ℕ} (a : Fin t ↪ Fin n) (π : Perm (Fin n)) :
    ∑ b, ind a b π = 1 := by
  have : ∀ b, ind a b π = if a.trans π.toEmbedding = b then 1 else 0 := by
    intro b
    unfold ind
    by_cases h : ∀ i, π (a i) = b i
    · rw [ite_eq_left h, ite_eq_left]
      ext i
      simp [h]
    · rw [ite_eq_right h, ite_eq_right]
      rintro rfl
      exact h (fun i => by simp)
  simp_rw [this]
  simp

theorem ecoord_ortho (n t : ℕ) (i j : Fin (rt n t)) :
    avg (fun π => ecoord n t i π * ecoord n t j π) = if i = j then 1 else 0 := by
  have hN : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 := (card_perm_pos n).ne'
  simp only [avg, ecoord]
  have h : ∀ π, Real.sqrt (Fintype.card (Perm (Fin n))) * (obasis n t i : PV n) π *
      (Real.sqrt (Fintype.card (Perm (Fin n))) * (obasis n t j : PV n) π) =
      Fintype.card (Perm (Fin n)) * ((obasis n t i : PV n) π * (obasis n t j : PV n) π) := by
    intro π
    linear_combination ((obasis n t i : PV n) π * (obasis n t j : PV n) π) * sqrt_card_mul_self n
  rw [Finset.sum_congr rfl (fun π _ => h π), ← Finset.mul_sum, sum_mul_obasis,
    mul_div_cancel_left₀ _ hN]

/-- Constant diagonal of the kernel (translation invariance of `W_t`). -/
theorem ecoord_diag (n t : ℕ) (π : Perm (Fin n)) : ∑ i, ecoord n t i π ^ 2 = rt n t := by
  have hf : ∀ σ : Perm (Fin n), ∑ i, ((obasis n t i : PV n) σ) ^ 2 =
      ∑ i, ((obasis n t i : PV n) 1) ^ 2 := by
    intro σ
    rw [sum_sq_obasis, sum_sq_obasis]
    have := norm_proj_shift (t := t) σ 1
    rw [mul_one] at this
    rw [this]
  have htot : ∑ σ : Perm (Fin n), ∑ i, ((obasis n t i : PV n) σ) ^ 2 = rt n t := by
    rw [Finset.sum_comm]
    simp_rw [sq, sum_mul_obasis]
    simp
  have hc : (Fintype.card (Perm (Fin n)) : ℝ) * ∑ i, ((obasis n t i : PV n) 1) ^ 2 = rt n t := by
    rw [← htot, Finset.sum_congr rfl (fun σ _ => hf σ)]
    simp [Finset.card_univ]
  calc ∑ i, ecoord n t i π ^ 2
      = (Fintype.card (Perm (Fin n)) : ℝ) * ∑ i, ((obasis n t i : PV n) π) ^ 2 := by
        simp only [ecoord, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.mul_sum]
    _ = rt n t := by rw [hf π, hc]

theorem ecoord_one_mem {n t : ℕ} (htn : t ≤ n) :
    ∃ c : Fin (rt n t) → ℝ, ∀ π, ∑ i, c i * ecoord n t i π = 1 := by
  have hone : (WithLp.toLp 2 (fun _ => (1 : ℝ)) : PV n) =
      ∑ b, indV (Fin.castLEEmb htn, b) := by
    apply PiLp.ext
    intro π
    rw [PV_sum_apply, PiLp.toLp_apply]
    exact (sum_ind_eq_one (Fin.castLEEmb htn) π).symm
  have hmem : (WithLp.toLp 2 (fun _ => (1 : ℝ)) : PV n) ∈ Wt n t := by
    rw [hone]
    exact Submodule.sum_mem _ (fun b _ => Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨c, hc⟩ := mem_comb _ hmem
  exact ⟨c, fun π => (hc π).symm⟩

/-- The `KData` of `W_t`. -/
noncomputable def permKData (n t : ℕ) (htn : t ≤ n) : KData (Perm (Fin n)) where
  r := rt n t
  e := ecoord n t
  ortho := ecoord_ortho n t
  diag := ecoord_diag n t
  one_mem := ecoord_one_mem htn

theorem rt_le (n t : ℕ) : rt n t ≤ (n.descFactorial t) ^ 2 := by
  have := finrank_range_le_card (R := ℝ) (indV (n := n) (t := t))
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at this
  rw [sq]
  exact this

/-- Every `t`-indicator is a combination of the coordinates. -/
theorem ind_comb {n t : ℕ} (a b : Fin t ↪ Fin n) :
    ∃ c : Fin (rt n t) → ℝ, ∀ π, ind a b π = ∑ i, c i * ecoord n t i π :=
  mem_comb (indV (a, b)) (Submodule.subset_span ⟨(a, b), rfl⟩)

/-- Every coordinate is a combination of `t`-indicators. -/
theorem ecoord_comb (n t : ℕ) (i : Fin (rt n t)) :
    ∃ c : (Fin t ↪ Fin n) × (Fin t ↪ Fin n) → ℝ,
      ∀ π, ecoord n t i π = ∑ p, c p * ind p.1 p.2 π := by
  have hi : (obasis n t i : PV n) ∈ Submodule.span ℝ (Set.range (indV (n := n) (t := t))) :=
    (obasis n t i).2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hi
  refine ⟨fun p => Real.sqrt (Fintype.card (Perm (Fin n))) * c p, fun π => ?_⟩
  simp only [ecoord, ← hc, PV_sum_apply, PiLp.smul_apply, smul_eq_mul, indV,
    Finset.mul_sum, mul_assoc]

lemma prodPoly_eval_one (q : ℕ) : (prodPoly q).eval 1 = (q.factorial : ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [prodPoly_succ, Polynomial.eval_mul, ih]
    simp [Nat.factorial_succ]
    ring

lemma card_extPerm {n s : ℕ} (a b : Fin s ↪ Fin n) :
    (extPerm a b).card = (n - s).factorial := by
  obtain ⟨⟨c, _, hpoly⟩, _⟩ := extPerm_length_poly s a b
  have h := congrArg (Polynomial.eval 1) hpoly
  simp [Polynomial.eval_finsetSum, prodPoly_eval_one] at h
  exact_mod_cast h

/-- A mapping indicator has average `1 / (n)_s`. -/
theorem avg_ind {n s : ℕ} (hsn : s ≤ n) (a b : Fin s ↪ Fin n) :
    avg (ind a b) = 1 / (n.descFactorial s : ℝ) := by
  have hsum : ∑ π, ind a b π = ((extPerm a b).card : ℝ) := by
    simp only [ind]
    rw [Finset.sum_boole]
    rfl
  rw [avg, hsum, card_extPerm, Fintype.card_perm, Fintype.card_fin,
    ← Nat.factorial_mul_descFactorial hsn]
  have h1 : ((n - s).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.descFactorial s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hsn).ne'
  push_cast
  field_simp

end TWisePerm
