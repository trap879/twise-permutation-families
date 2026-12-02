import TWisePerm.PermBasis
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The reproducing kernel of `W_t` is integer-valued

`K(g, h) = K(1, g⁻¹h)` by left invariance, and `K(1, σ)` is the trace of right translation by `σ`
on `W_t`. That trace is an integer because right translation preserves the lattice of
integer-valued functions spanned by the indicators, which is a free `ℤ`-module whose basis is an
`ℝ`-basis of `W_t`.
-/

namespace TWisePerm

open Finset Equiv Module Matrix
open scoped InnerProductSpace

variable {n t : ℕ}

/-! ### Translations of functions on `S_n` -/

/-- Translation of functions on `S_n` by a permutation of `S_n`. -/
noncomputable def transl (e : Perm (Perm (Fin n))) : PV n ≃ₗᵢ[ℝ] PV n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

lemma transl_apply (e : Perm (Perm (Fin n))) (v : PV n) (π : Perm (Fin n)) :
    transl e v π = v (e.symm π) := rfl

/-- A translation sending indicators to indicators preserves `W_t`. -/
lemma transl_mem_Wt (e : Perm (Perm (Fin n)))
    (f : (Fin t ↪ Fin n) × (Fin t ↪ Fin n) → (Fin t ↪ Fin n) × (Fin t ↪ Fin n))
    (hf : ∀ p, transl e (indV p) = indV (f p)) {x : PV n} (hx : x ∈ Wt n t) :
    transl e x ∈ Wt n t := by
  have hle : (Wt n t).map (transl e).toLinearEquiv.toLinearMap ≤ Wt n t := by
    rw [Wt, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨f p, (hf p).symm⟩
  exact hle ⟨x, hx, rfl⟩

lemma transl_mulLeft_indV (y : Perm (Fin n)) (p : (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) :
    transl (Equiv.mulLeft y) (indV p) = indV (p.1, p.2.trans y.toEmbedding) := by
  ext π
  simp [transl_apply, indV, ind, Equiv.symm_apply_eq]

lemma transl_mulRight_indV (σ : Perm (Fin n)) (p : (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) :
    transl (Equiv.mulRight σ).symm (indV p) = indV (p.1.trans σ.toEmbedding, p.2) := by
  ext π
  simp [transl_apply, indV, ind]

lemma Wt_map_mulLeft (y : Perm (Fin n)) :
    (Wt n t).map (transl (Equiv.mulLeft y)).toLinearEquiv.toLinearMap = Wt n t := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact transl_mem_Wt _ _ (transl_mulLeft_indV y) hx
  · intro x hx
    refine ⟨transl (Equiv.mulLeft y⁻¹) x, transl_mem_Wt _ _ (transl_mulLeft_indV y⁻¹) hx, ?_⟩
    ext π
    show transl (Equiv.mulLeft y) (transl (Equiv.mulLeft y⁻¹) x) π = x π
    simp [transl_apply]

lemma starProj_congr {U V : Submodule ℝ (PV n)} (h : U = V) [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (x : PV n) : U.starProjection x = V.starProjection x := by
  subst h; rfl

/-! ### The normalized kernel and its left invariance -/

/-- `S g h = ∑ b_i(g) b_i(h)` for the orthonormal basis `b` of `W_t`. -/
noncomputable def Sk (n t : ℕ) (g h : Perm (Fin n)) : ℝ :=
  ∑ i, (obasis n t i : PV n) g * (obasis n t i : PV n) h

lemma Sk_eq_inner (g h : Perm (Fin n)) :
    Sk n t g h = ⟪(Wt n t).starProjection (EuclideanSpace.single g (1 : ℝ)),
      (Wt n t).starProjection (EuclideanSpace.single h (1 : ℝ))⟫_ℝ := by
  rw [Submodule.starProjection_apply, Submodule.starProjection_apply, ← Submodule.coe_inner,
    ← (obasis n t).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp

lemma Sk_mul_left (y g h : Perm (Fin n)) : Sk n t (y * g) (y * h) = Sk n t g h := by
  have key : ∀ x, (Wt n t).starProjection (transl (Equiv.mulLeft y) x) =
      transl (Equiv.mulLeft y) ((Wt n t).starProjection x) := by
    intro x
    have := Submodule.starProjection_map_apply (transl (Equiv.mulLeft y)) (Wt n t)
      (transl (Equiv.mulLeft y) x)
    rw [LinearIsometryEquiv.symm_apply_apply] at this
    rw [← this]
    exact (starProj_congr (Wt_map_mulLeft y) _).symm
  have hδ : ∀ g : Perm (Fin n), (EuclideanSpace.single (y * g) (1 : ℝ) : PV n) =
      transl (Equiv.mulLeft y) (EuclideanSpace.single g 1) :=
    fun g => by convert (EuclideanSpace.piLpCongrLeft_single (Equiv.mulLeft y) g (1 : ℝ)).symm <;> rfl
  rw [Sk_eq_inner, Sk_eq_inner, hδ, hδ, key, key, LinearIsometryEquiv.inner_map_map]

lemma K_eq (htn : t ≤ n) (g h : Perm (Fin n)) :
    (permKData n t htn).K g h = (Fintype.card (Perm (Fin n)) : ℝ) * Sk n t g h := by
  simp only [KData.K, permKData, ecoord, Sk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card (Perm (Fin n))))
  calc _ = (Real.sqrt (Fintype.card (Perm (Fin n))) * Real.sqrt (Fintype.card (Perm (Fin n)))) *
        ((obasis n t i : PV n) g * (obasis n t i : PV n) h) := by ring
    _ = _ := by rw [hs]

/-! ### Right translation and its trace -/

lemma transl_mulRight_mem (σ : Perm (Fin n)) {x : PV n} (hx : x ∈ Wt n t) :
    transl (Equiv.mulRight σ).symm x ∈ Wt n t :=
  transl_mem_Wt _ _ (transl_mulRight_indV σ) hx

/-- Right translation by `σ` restricted to `W_t`. -/
noncomputable def rtr (n t : ℕ) (σ : Perm (Fin n)) : Wt n t →ₗ[ℝ] Wt n t :=
  (transl (Equiv.mulRight σ).symm).toLinearEquiv.toLinearMap.restrict
    (fun _ hx => transl_mulRight_mem σ hx)

lemma rtr_coe (σ : Perm (Fin n)) (x : Wt n t) :
    (rtr n t σ x : PV n) = transl (Equiv.mulRight σ).symm (x : PV n) := rfl

lemma trace_rtr (σ : Perm (Fin n)) :
    LinearMap.trace ℝ _ (rtr n t σ) = (Fintype.card (Perm (Fin n)) : ℝ) * Sk n t 1 σ := by
  rw [LinearMap.trace_eq_sum_inner _ (obasis n t)]
  have h1 : ∀ i, ⟪obasis n t i, rtr n t σ (obasis n t i)⟫_ℝ =
      ∑ π, (obasis n t i : PV n) π * (obasis n t i : PV n) (π * σ) := by
    intro i
    rw [Submodule.coe_inner, rtr_coe, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [transl_apply, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ π : Perm (Fin n),
      ∑ i, (obasis n t i : PV n) π * (obasis n t i : PV n) (π * σ) = Sk n t 1 σ := by
    intro π
    have := Sk_mul_left (t := t) π 1 σ
    rw [mul_one] at this
    rw [← this]
    rfl
  simp_rw [h2]
  simp

/-! ### The integer lattice spanned by the indicators -/

/-- Integer-valued mapping indicators. -/
noncomputable def indZ (p : (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) : Perm (Fin n) → ℤ :=
  fun π => if ∀ i, π (p.1 i) = p.2 i then 1 else 0

/-- The lattice spanned by the integer indicators. -/
noncomputable def Lam (n t : ℕ) : Submodule ℤ (Perm (Fin n) → ℤ) :=
  Submodule.span ℤ (Set.range (indZ (n := n) (t := t)))

/-- Casting integer functions to real vectors. -/
noncomputable def castV (n : ℕ) : (Perm (Fin n) → ℤ) →ₗ[ℤ] PV n where
  toFun f := WithLp.toLp 2 (fun π => (f π : ℝ))
  map_add' f g := by ext π; simp
  map_smul' c f := by ext π; simp

lemma castV_apply (f : Perm (Fin n) → ℤ) (π : Perm (Fin n)) : castV n f π = (f π : ℝ) := rfl

lemma castV_indZ (p : (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) : castV n (indZ p) = indV p := by
  ext π
  simp only [castV_apply, indZ, indV, ind, PiLp.toLp_apply]
  split_ifs <;> simp

lemma castV_funLeft (σ : Perm (Fin n)) (f : Perm (Fin n) → ℤ) :
    castV n (LinearMap.funLeft ℤ ℤ (· * σ) f) = transl (Equiv.mulRight σ).symm (castV n f) := by
  ext π
  simp [castV_apply, transl_apply, LinearMap.funLeft_apply]

lemma funLeft_mem_Lam (σ : Perm (Fin n)) {f : Perm (Fin n) → ℤ} (hf : f ∈ Lam n t) :
    LinearMap.funLeft ℤ ℤ (· * σ) f ∈ Lam n t := by
  have hle : (Lam n t).map (LinearMap.funLeft ℤ ℤ (· * σ)) ≤ Lam n t := by
    rw [Lam, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨(p.1.trans σ.toEmbedding, p.2), ?_⟩
    funext π
    simp only [indZ, LinearMap.funLeft_apply]
    split_ifs <;> simp_all
  exact hle ⟨f, hf, rfl⟩

/-- Rank of the lattice. -/
noncomputable def kL (n t : ℕ) : ℕ :=
  (Submodule.basisOfPid (Pi.basisFun ℤ (Perm (Fin n))) (Lam n t)).1

/-- A `ℤ`-basis of the lattice. -/
noncomputable def bL (n t : ℕ) : Basis (Fin (kL n t)) ℤ (Lam n t) :=
  (Submodule.basisOfPid (Pi.basisFun ℤ (Perm (Fin n))) (Lam n t)).2

/-- The lattice basis as real vectors. -/
noncomputable def wR (n t : ℕ) (j : Fin (kL n t)) : PV n := castV n (bL n t j : Perm (Fin n) → ℤ)

lemma Lam_eq_span :
    Submodule.span ℤ (Set.range fun j => (bL n t j : Perm (Fin n) → ℤ)) = Lam n t := by
  have h := congrArg (Submodule.map (Lam n t).subtype) (bL n t).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h

lemma span_wR : Submodule.span ℝ (Set.range (wR n t)) = Wt n t := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hle : (Lam n t).map (castV n) ≤ (Wt n t).restrictScalars ℤ := by
      rw [Lam, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨p, (castV_indZ p).symm⟩
    exact hle ⟨_, (bL n t j).2, rfl⟩
  · rw [Wt, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have hle : (Lam n t).map (castV n) ≤
        (Submodule.span ℝ (Set.range (wR n t))).restrictScalars ℤ := by
      rw [← Lam_eq_span, Submodule.map_span, ← Set.range_comp]
      exact Submodule.span_le_restrictScalars ℤ ℝ _
    rw [← castV_indZ]
    exact hle ⟨_, Submodule.subset_span ⟨p, rfl⟩, rfl⟩

lemma wZ_linInd : LinearIndependent ℤ (fun j => (bL n t j : Perm (Fin n) → ℤ)) :=
  (bL n t).linearIndependent.map' (Lam n t).subtype (Submodule.ker_subtype _)

lemma wR_linInd : LinearIndependent ℝ (wR n t) := by
  classical
  let M : Matrix (Perm (Fin n)) (Fin (kL n t)) ℤ := fun π j => (bL n t j : Perm (Fin n) → ℤ) π
  have hG : (M.transpose * M).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hMv : M *ᵥ v = 0 := by
      have h := (show v ⬝ᵥ ((M.transpose * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v M.transpose,
          Matrix.vecMul_transpose])
      rw [hv, dotProduct_zero] at h
      exact dotProduct_self_eq_zero.mp h.symm
    have hsum : ∑ j, v j • (bL n t j : Perm (Fin n) → ℤ) = 0 := by
      rw [← hMv]
      funext π
      simp [Matrix.mulVec, dotProduct, M, Finset.sum_apply, mul_comm]
    exact hv0 (funext (Fintype.linearIndependent_iff.mp wZ_linInd v hsum))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let MR : Matrix (Perm (Fin n)) (Fin (kL n t)) ℝ := M.map (Int.castRingHom ℝ)
  have hMc : MR *ᵥ c = 0 := by
    funext π
    have := congrArg (fun v : PV n => v π) hc
    show ∑ x, (((bL n t x : Perm (Fin n) → ℤ) π : ℤ) : ℝ) * c x = 0
    simpa [wR, castV_apply, mul_comm] using this
  have hdet : (MR.transpose * MR).det ≠ 0 := by
    have hm : MR.transpose * MR = (M.transpose * M).map (Int.castRingHom ℝ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    have hd : ((M.transpose * M).map (Int.castRingHom ℝ)).det =
        Int.castRingHom ℝ (M.transpose * M).det := ((Int.castRingHom ℝ).map_det _).symm
    rw [hm, hd, eq_intCast]
    exact_mod_cast hG
  have hc0 : c = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨c, hne, by rw [← Matrix.mulVec_mulVec, hMc, Matrix.mulVec_zero]⟩)
  intro i
  rw [hc0]
  rfl

/-- The lattice basis as a real basis of `W_t`. -/
noncomputable def BW (n t : ℕ) : Basis (Fin (kL n t)) ℝ (Wt n t) :=
  (Basis.span wR_linInd).map (LinearEquiv.ofEq _ _ span_wR)

lemma BW_coe (j : Fin (kL n t)) : (BW n t j : PV n) = wR n t j := by
  simp [BW, Basis.span_apply]

lemma trace_rtr_int (σ : Perm (Fin n)) : ∃ m : ℤ, LinearMap.trace ℝ _ (rtr n t σ) = m := by
  classical
  let A : Fin (kL n t) → Fin (kL n t) → ℤ := fun j i =>
    (bL n t).repr ⟨LinearMap.funLeft ℤ ℤ (· * σ) (bL n t j), funLeft_mem_Lam σ (bL n t j).2⟩ i
  have hA : ∀ j, rtr n t σ (BW n t j) = ∑ i, (A j i : ℝ) • BW n t i := by
    intro j
    apply Subtype.ext
    rw [rtr_coe, Submodule.coe_sum]
    simp only [Submodule.coe_smul, BW_coe]
    have hsum := congrArg (fun x : Lam n t => castV n (x : Perm (Fin n) → ℤ))
      ((bL n t).sum_repr ⟨_, funLeft_mem_Lam σ (bL n t j).2⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at hsum
    rw [wR, ← castV_funLeft, ← hsum]
    simp [A, wR, Int.cast_smul_eq_zsmul]
  refine ⟨∑ j, A j j, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ (BW n t), Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hA, Basis.repr_sum_self]

theorem permK_int {n t : ℕ} (htn : t ≤ n) :
    ∃ Kint : Perm (Fin n) → Perm (Fin n) → ℤ,
      ∀ g h, (permKData n t htn).K g h = Kint g h := by
  have hint : ∀ σ : Perm (Fin n), ∃ m : ℤ,
      (Fintype.card (Perm (Fin n)) : ℝ) * Sk n t 1 σ = m := fun σ => by
    obtain ⟨m, hm⟩ := trace_rtr_int (t := t) σ
    exact ⟨m, by rw [← trace_rtr, hm]⟩
  choose m hm using hint
  refine ⟨fun g h => m (g⁻¹ * h), fun g h => ?_⟩
  have hS := Sk_mul_left (t := t) g 1 (g⁻¹ * h)
  simp only [mul_one, mul_inv_cancel_left] at hS
  rw [K_eq, ← hm, hS]

end TWisePerm
