import TWisePerm.Caratheodory
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A frame by conditional expectations and a positive law with a prescribed reserve
(Lemmas 3.1 and 3.2 of the paper)
-/

namespace TWisePerm

open Finset

namespace KData

variable {X : Type*} [Fintype X] (D : KData X)

/-! ### Greedy conditional expectations for the frame -/

/-- Second-moment defect of a list of points. -/
noncomputable def frA {k : ℕ} (h : Fin k → X) (i j : Fin D.r) : ℝ :=
  ∑ l, D.e i (h l) * D.e j (h l) - k * (if i = j then 1 else 0)

/-- First-moment defect of a list of points. -/
noncomputable def frB {k : ℕ} (h : Fin k → X) (i : Fin D.r) : ℝ :=
  ∑ l, D.e i (h l) - k * D.xbar i

/-- Potential of a list of points. -/
noncomputable def frPhi {k : ℕ} (h : Fin k → X) : ℝ :=
  ∑ i, ∑ j, D.frA h i j ^ 2 + D.r * ∑ i, D.frB h i ^ 2

/-- Linear part of the increment of the potential when appending `x`. -/
noncomputable def frL {k : ℕ} (h : Fin k → X) (x : X) : ℝ :=
  ∑ i, ∑ j, D.frA h i j * (D.e i x * D.e j x - if i = j then 1 else 0) +
    D.r * ∑ i, D.frB h i * (D.e i x - D.xbar i)

lemma frA_snoc {k : ℕ} (h : Fin k → X) (x : X) (i j : Fin D.r) :
    D.frA (Fin.snoc h x : Fin (k + 1) → X) i j =
      D.frA h i j + (D.e i x * D.e j x - if i = j then 1 else 0) := by
  simp only [frA, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast; ring

lemma frB_snoc {k : ℕ} (h : Fin k → X) (x : X) (i : Fin D.r) :
    D.frB (Fin.snoc h x : Fin (k + 1) → X) i = D.frB h i + (D.e i x - D.xbar i) := by
  simp only [frB, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast; ring

lemma sq_defect_sum (x : X) :
    ∑ i, ∑ j, (D.e i x * D.e j x - if i = j then 1 else 0) ^ 2 = (D.r : ℝ) ^ 2 - D.r := by
  have h1 : ∀ i j, (D.e i x * D.e j x - if i = j then (1 : ℝ) else 0) ^ 2 =
      D.e i x ^ 2 * D.e j x ^ 2 + (if i = j then 1 - 2 * D.e i x ^ 2 else 0) := by
    intro i j
    split_ifs with hij
    · subst hij; ring
    · ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, D.diag x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sq_dev_sum [Nonempty X] (x : X) : ∑ i, (D.e i x - D.xbar i) ^ 2 = D.r - 1 := by
  have h1 : ∀ i, (D.e i x - D.xbar i) ^ 2 =
      D.e i x ^ 2 - 2 * (D.e i x * D.xbar i) + D.xbar i ^ 2 := fun i => by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, D.diag,
    D.dot_xbar, D.xbar_sq_sum]
  ring

lemma frPhi_snoc [Nonempty X] {k : ℕ} (h : Fin k → X) (x : X) :
    D.frPhi (Fin.snoc h x : Fin (k + 1) → X) =
      D.frPhi h + 2 * D.frL h x + 2 * D.r * (D.r - 1) := by
  have e1 : ∀ i j, D.frA (Fin.snoc h x : Fin (k + 1) → X) i j ^ 2 =
      D.frA h i j ^ 2 + 2 * (D.frA h i j * (D.e i x * D.e j x - if i = j then 1 else 0)) +
        (D.e i x * D.e j x - if i = j then 1 else 0) ^ 2 := by
    intro i j; rw [frA_snoc]; ring
  have e2 : ∀ i, D.frB (Fin.snoc h x : Fin (k + 1) → X) i ^ 2 =
      D.frB h i ^ 2 + 2 * (D.frB h i * (D.e i x - D.xbar i)) + (D.e i x - D.xbar i) ^ 2 := by
    intro i; rw [frB_snoc]; ring
  have s1 : ∑ i, ∑ j, D.frA (Fin.snoc h x : Fin (k + 1) → X) i j ^ 2 =
      ∑ i, ∑ j, D.frA h i j ^ 2 +
        2 * ∑ i, ∑ j, D.frA h i j * (D.e i x * D.e j x - if i = j then 1 else 0) +
        ∑ i, ∑ j, (D.e i x * D.e j x - if i = j then 1 else 0) ^ 2 := by
    simp only [e1, Finset.sum_add_distrib, Finset.mul_sum]
  have s2 : ∑ i, D.frB (Fin.snoc h x : Fin (k + 1) → X) i ^ 2 =
      ∑ i, D.frB h i ^ 2 + 2 * ∑ i, D.frB h i * (D.e i x - D.xbar i) +
        ∑ i, (D.e i x - D.xbar i) ^ 2 := by
    simp only [e2, Finset.sum_add_distrib, Finset.mul_sum]
  rw [frPhi, s1, s2, D.sq_defect_sum, D.sq_dev_sum, frPhi, frL]
  ring

lemma card_ne_zero' [Nonempty X] : (Fintype.card X : ℝ) ≠ 0 := by
  exact_mod_cast Fintype.card_pos.ne'

lemma sum_ee_sub [Nonempty X] (i j : Fin D.r) :
    ∑ x, (D.e i x * D.e j x - if i = j then 1 else 0) = 0 := by
  have := D.ortho i j
  unfold avg at this
  rw [div_eq_iff card_ne_zero'] at this
  rw [Finset.sum_sub_distrib, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_e_sub [Nonempty X] (i : Fin D.r) : ∑ x, (D.e i x - D.xbar i) = 0 := by
  have : D.xbar i = (∑ x, D.e i x) / Fintype.card X := rfl
  rw [eq_div_iff card_ne_zero'] at this
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← this]
  ring

lemma sum_frL [Nonempty X] {k : ℕ} (h : Fin k → X) : ∑ x, D.frL h x = 0 := by
  simp only [frL, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 1; arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, D.sum_ee_sub, D.sum_e_sub, mul_zero, Finset.sum_const_zero,
    add_zero]

lemma exists_le_zero_of_sum [Nonempty X] (f : X → ℝ) (hf : ∑ x, f x = 0) : ∃ x, f x ≤ 0 := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  have := Finset.sum_pos (fun x _ => hne x) Finset.univ_nonempty
  linarith

lemma exists_frPhi [Nonempty X] (k : ℕ) :
    ∃ h : Fin k → X, D.frPhi h ≤ k * (2 * D.r * (D.r - 1)) := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp [frPhi, frA, frB]⟩
  | succ k ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨x, hx⟩ := exists_le_zero_of_sum _ (D.sum_frL h)
    refine ⟨Fin.snoc h x, ?_⟩
    rw [D.frPhi_snoc]
    push_cast
    linarith

/-- **Frame lemma** (existence form of Lemma 3.1). With `m = 512 r²` points, the empirical
second-moment matrix is within `1/16` of the identity in Frobenius norm, and the empirical mean is
within `1/(16√r)` of `x̄`. -/
theorem exists_frame [Nonempty X] :
    ∃ h : Fin (512 * D.r ^ 2) → X,
      (∑ i, ∑ j, ((∑ k, D.e i (h k) * D.e j (h k)) / (512 * D.r ^ 2 : ℝ) -
          (if i = j then 1 else 0)) ^ 2 ≤ 1 / 256) ∧
      ((D.r : ℝ) * ∑ i, ((∑ k, D.e i (h k)) / (512 * D.r ^ 2 : ℝ) - D.xbar i) ^ 2 ≤ 1 / 256) := by
  obtain ⟨h, hh⟩ := D.exists_frPhi (512 * D.r ^ 2)
  refine ⟨h, ?_, ?_⟩ <;> push_cast at hh
  all_goals
    have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
    have hM : (0 : ℝ) < 512 * (D.r : ℝ) ^ 2 := by
      have := D.r_pos; positivity
    have hkey : (512 * (D.r : ℝ) ^ 2) * (2 * D.r * (D.r - 1)) ≤
        1 / 256 * (512 * (D.r : ℝ) ^ 2) ^ 2 := by
      have : (0 : ℝ) ≤ (D.r : ℝ) ^ 3 := by positivity
      nlinarith
    have hA2 : 0 ≤ ∑ i, ∑ j, D.frA h i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB2 : 0 ≤ (D.r : ℝ) * ∑ i, D.frB h i ^ 2 :=
      mul_nonneg hr0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hP : D.frPhi h = ∑ i, ∑ j, D.frA h i j ^ 2 + D.r * ∑ i, D.frB h i ^ 2 := rfl
  · have hA : ∀ i j, (∑ k, D.e i (h k) * D.e j (h k)) / (512 * D.r ^ 2 : ℝ) -
        (if i = j then 1 else 0) = D.frA h i j / (512 * D.r ^ 2 : ℝ) := by
      intro i j
      simp only [frA]; push_cast
      rw [eq_div_iff hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne']; ring
    simp only [hA, div_pow, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hB : ∀ i, (∑ k, D.e i (h k)) / (512 * D.r ^ 2 : ℝ) - D.xbar i =
        D.frB h i / (512 * D.r ^ 2 : ℝ) := by
      intro i
      simp only [frB]; push_cast
      rw [eq_div_iff hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne']; ring
    simp only [hB, div_pow, ← Finset.sum_div, ← mul_div_assoc]
    rw [div_le_iff₀ (by positivity)]
    linarith

/-! ### The reserve law -/

lemma sq_wsum_le {γ : Type*} [Fintype γ] (ρ x : γ → ℝ) (hρ : ∀ k, 0 ≤ ρ k)
    (h1 : ∑ k, ρ k = 1) : (∑ k, ρ k * x k) ^ 2 ≤ ∑ k, ρ k * x k ^ 2 := by
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun k => ρ k * x k)
    (f := ρ) (g := fun k => ρ k * x k ^ 2) (fun k _ => hρ k)
    (fun k _ => mul_nonneg (hρ k) (sq_nonneg _)) (fun k _ => le_of_eq (by ring))
  rwa [h1, one_mul] at this

lemma young16 (a b : ℝ) : (a + b) ^ 2 ≤ 16 / 15 * a ^ 2 + 16 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 15 * b)]

lemma young9 (a b : ℝ) : (a + b) ^ 2 ≤ 9 * a ^ 2 + 9 / 8 * b ^ 2 := by
  nlinarith [sq_nonneg (8 * a - b)]

/-- **Positive law with a prescribed reserve, compressed** (Lemma 3.2). For any reserve list `g`
with positive probability weights `ρ`, there are `r` further points `ν` with nonnegative weights
`w` such that the weights `w` on `ν` and `ρ k / (2r)` on `g k` integrate `W` exactly. -/
theorem exists_reserve_law [Nonempty X] {γ : Type*} [Fintype γ] (g : γ → X) (ρ : γ → ℝ)
    (hρ : ∀ k, 0 < ρ k) (hρ1 : ∑ k, ρ k = 1) :
    ∃ (ν : Fin D.r → X) (w : Fin D.r → ℝ), (∀ k, 0 ≤ w k) ∧
      D.Exact (Sum.elim ν g) (Sum.elim w (fun k => ρ k / (2 * D.r))) := by
  classical
  obtain ⟨h, hfr1, hfr2⟩ := D.exists_frame
  have hr : 0 < D.r := D.r_pos
  have hr' : (0 : ℝ) < D.r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ D.r := by exact_mod_cast hr
  set M : ℝ := 512 * (D.r : ℝ) ^ 2 with hM_def
  have hM : 0 < M := by positivity
  have hM1 : 1 ≤ M := by nlinarith
  -- the frame operator
  set Bm : Matrix (Fin D.r) (Fin D.r) ℝ := fun i j => (∑ k, D.e i (h k) * D.e j (h k)) / M
    with hBm
  have hB : ∀ z : Fin D.r → ℝ, ∑ i, (Bm.mulVec z i - z i) ^ 2 ≤ 1 / 256 * ∑ i, z i ^ 2 := by
    intro z
    have hrow : ∀ i, Bm.mulVec z i - z i = ∑ j, (Bm i j - if i = j then 1 else 0) * z j := by
      intro i
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    calc ∑ i, (Bm.mulVec z i - z i) ^ 2
        = ∑ i, (∑ j, (Bm i j - if i = j then 1 else 0) * z j) ^ 2 := by simp only [hrow]
      _ ≤ ∑ i, (∑ j, (Bm i j - if i = j then 1 else 0) ^ 2) * ∑ j, z j ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, ∑ j, (Bm i j - if i = j then 1 else 0) ^ 2) * ∑ j, z j ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ 1 / 256 * ∑ j, z j ^ 2 :=
          mul_le_mul_of_nonneg_right hfr1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hinj : Function.Injective Bm.mulVec := by
    intro z1 z2 hz
    have h0 : Bm.mulVec (z1 - z2) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have h1 := hB (z1 - z2)
    simp only [h0, Pi.zero_apply, zero_sub, neg_sq] at h1
    have hs : ∑ i, (z1 - z2) i ^ 2 = 0 := by
      have : 0 ≤ ∑ i, (z1 - z2) i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((z1 - z2) i))).1 hs i
      (Finset.mem_univ _)
    have h3 : (z1 - z2) i = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    simpa [sub_eq_zero] using h3
  have hsurj : Function.Surjective Bm.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  -- the target of the correction
  set η : ℝ := 1 / (2 * D.r) with hη
  set c : Fin D.r → ℝ := fun i => ∑ k, ρ k * D.e i (g k) with hc_def
  set μ : Fin D.r → ℝ := fun i => (∑ l, D.e i (h l)) / M with hμ_def
  set y : Fin D.r → ℝ := fun i => D.xbar i - η * c i - μ i with hy_def
  obtain ⟨z, hz⟩ := hsurj y
  have hc : ∑ i, c i ^ 2 ≤ D.r := by
    calc ∑ i, c i ^ 2 ≤ ∑ i, ∑ k, ρ k * D.e i (g k) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            sq_wsum_le ρ (fun k => D.e i (g k)) (fun k => (hρ k).le) hρ1
      _ = ∑ k, ρ k * ∑ i, D.e i (g k) ^ 2 := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = D.r := by simp only [D.diag, ← Finset.sum_mul, hρ1, one_mul]
  have hyb : D.r * ∑ i, y i ^ 2 ≤ 81 / 256 := by
    have hsum : ∑ i, y i ^ 2 ≤
        9 * ∑ i, (μ i - D.xbar i) ^ 2 + 9 / 8 * η ^ 2 * ∑ i, c i ^ 2 := by
      calc ∑ i, y i ^ 2 ≤ ∑ i, (9 * (μ i - D.xbar i) ^ 2 + 9 / 8 * η ^ 2 * c i ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have e : y i = (D.xbar i - μ i) + -(η * c i) := by simp only [hy_def]; ring
            rw [e]
            calc _ ≤ 9 * (D.xbar i - μ i) ^ 2 + 9 / 8 * (-(η * c i)) ^ 2 := young9 _ _
              _ = _ := by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hη2 : η ^ 2 * (D.r : ℝ) ^ 2 = 1 / 4 := by
      rw [hη]; field_simp; ring
    have h1 : D.r * ∑ i, y i ^ 2 ≤
        9 * (D.r * ∑ i, (μ i - D.xbar i) ^ 2) + 9 / 8 * η ^ 2 * (D.r * ∑ i, c i ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsum hr'.le
      linarith
    have h2 : η ^ 2 * (D.r * ∑ i, c i ^ 2) ≤ 1 / 4 := by
      calc η ^ 2 * (D.r * ∑ i, c i ^ 2) ≤ η ^ 2 * (D.r * D.r) := by gcongr
        _ = 1 / 4 := by rw [← hη2]; ring
    have h3 : D.r * ∑ i, (μ i - D.xbar i) ^ 2 ≤ 1 / 256 := hfr2
    linarith
  have hzB : ∑ i, (y i - z i) ^ 2 ≤ 1 / 256 * ∑ i, z i ^ 2 := by
    have := hB z; rwa [hz] at this
  have hz2 : D.r * ∑ i, z i ^ 2 < 1 := by
    have hY : ∑ i, z i ^ 2 ≤ 16 / 15 * ∑ i, y i ^ 2 + 16 * ∑ i, (y i - z i) ^ 2 := by
      calc ∑ i, z i ^ 2 = ∑ i, (y i + -(y i - z i)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ ≤ ∑ i, (16 / 15 * y i ^ 2 + 16 * (-(y i - z i)) ^ 2) :=
            Finset.sum_le_sum fun i _ => young16 _ _
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
    have hSz : ∑ i, z i ^ 2 ≤ 256 / 225 * ∑ i, y i ^ 2 := by linarith
    calc D.r * ∑ i, z i ^ 2 ≤ D.r * (256 / 225 * ∑ i, y i ^ 2) :=
          mul_le_mul_of_nonneg_left hSz hr'.le
      _ = 256 / 225 * (D.r * ∑ i, y i ^ 2) := by ring
      _ < 1 := by linarith
  have hsq : ∀ p : X, (∑ i, D.e i p * z i) ^ 2 < 1 := by
    intro p
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => D.e i p) z
    rw [D.diag p] at cs
    exact lt_of_le_of_lt cs hz2
  -- frame weights
  set q : Fin (512 * D.r ^ 2) → ℝ := fun l => (1 + ∑ i, D.e i (h l) * z i) / M with hq_def
  have hq0 : ∀ l, 0 ≤ q l := by
    intro l
    have := hsq (h l)
    exact div_nonneg (by nlinarith) hM.le
  have hq2 : ∀ l, q l ≤ 2 := by
    intro l
    have := hsq (h l)
    rw [hq_def, div_le_iff₀ hM]
    nlinarith
  have hq_exact : ∀ i, ∑ l, q l * D.e i (h l) = D.xbar i - η * c i := by
    intro i
    have hBz : Bm.mulVec z i = y i := congrFun hz i
    have e1 : ∑ l, q l * D.e i (h l) = μ i + Bm.mulVec z i := by
      calc ∑ l, q l * D.e i (h l)
          = ∑ l, (D.e i (h l) / M + ∑ j, D.e i (h l) * D.e j (h l) / M * z j) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hq_def]
            dsimp only
            rw [add_div, add_mul, Finset.sum_div, Finset.sum_mul]
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ l, D.e i (h l)) / M + ∑ j, (∑ l, D.e i (h l) * D.e j (h l)) / M * z j := by
            rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_div, Finset.sum_mul]
        _ = μ i + Bm.mulVec z i := by
            simp only [hμ_def, hBm, Matrix.mulVec, dotProduct]
    rw [e1, hBz, hy_def]
    ring
  have hres : ∀ i, ∑ k, ρ k / (2 * D.r) * D.e i (g k) = η * c i := by
    intro i
    rw [hc_def, hη]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- the combined law
  set P : Fin (512 * D.r ^ 2) ⊕ γ → X := Sum.elim h g with hP
  set yv : Fin (512 * D.r ^ 2) ⊕ γ → ℝ := Sum.elim q (fun k => ρ k / (2 * D.r)) with hyv
  have hexact : D.Exact P yv := by
    intro i
    rw [Fintype.sum_sum_type]
    simp only [hP, hyv, Sum.elim_inl, Sum.elim_inr]
    rw [hq_exact i, hres i]
    ring
  set F : Finset (Fin (512 * D.r ^ 2) ⊕ γ) := (Finset.univ).disjSum (∅ : Finset γ) with hF
  obtain ⟨y', hy'out, hy'box, -, hy'sum, hy'card⟩ :=
    exists_box_reduction (r := D.r) (fun idx i => D.e i (P idx)) F 0 2 yv (by
      intro k hk
      rcases k with l | k
      · exact ⟨hq0 l, hq2 l⟩
      · simp [hF] at hk)
  have hy'exact : D.Exact P y' := by
    intro i
    have := congrFun hy'sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact hexact i
  have hy'res : ∀ k, y' (Sum.inr k) = ρ k / (2 * D.r) := by
    intro k
    rw [hy'out _ (by simp [hF])]
    rfl
  have hy'nonneg : ∀ idx, 0 ≤ y' idx := by
    intro idx
    rcases idx with l | k
    · exact (hy'box _ (by simp [hF])).1
    · rw [hy'res]; exact div_nonneg (hρ k).le (by positivity)
  have hsum1 : ∑ idx, y' idx = 1 := Exact.sum_eq_one D hy'exact
  have hle1 : ∀ idx, y' idx ≤ 1 := fun idx =>
    hsum1 ▸ Finset.single_le_sum (fun j _ => hy'nonneg j) (Finset.mem_univ idx)
  -- re-indexing the support of the frame part
  set S : Finset (Fin (512 * D.r ^ 2)) := Finset.univ.filter (fun l => y' (Sum.inl l) ≠ 0)
    with hS
  have hScard : S.card ≤ D.r := by
    rw [← Finset.card_map Function.Embedding.inl]
    refine le_trans (Finset.card_le_card ?_) hy'card
    intro k hk
    rw [Finset.mem_map] at hk
    obtain ⟨l, hl, hk⟩ := hk
    subst hk
    rw [hS, Finset.mem_filter] at hl
    rw [Finset.mem_filter]
    refine ⟨by simp [hF], lt_of_le_of_ne (hy'nonneg _) (Ne.symm hl.2), ?_⟩
    have := hle1 (Sum.inl l)
    simp only [Function.Embedding.inl_apply]
    linarith
  set emb := S.orderEmbOfFin rfl with hemb
  set x0 : X := Classical.arbitrary X
  set ν : Fin D.r → X := fun j => if hj : j.val < S.card then h (emb ⟨j.val, hj⟩) else x0
    with hν
  set w : Fin D.r → ℝ := fun j => if hj : j.val < S.card then y' (Sum.inl (emb ⟨j.val, hj⟩))
    else 0 with hw
  refine ⟨ν, w, ?_, ?_⟩
  · intro j
    rw [hw]
    dsimp only
    split_ifs
    · exact hy'nonneg _
    · exact le_refl 0
  · intro i
    have hwν : ∀ j : Fin D.r, ∀ hj : j.val < S.card, w j * D.e i (ν j) =
        y' (Sum.inl (emb ⟨j.val, hj⟩)) * D.e i (h (emb ⟨j.val, hj⟩)) := by
      intro j hj
      simp only [hw, hν, hj, ↓reduceDIte]
    have hlt : ∀ j : Fin D.r, w j * D.e i (ν j) ≠ 0 → j.val < S.card := by
      intro j hj
      by_contra hc
      apply hj
      simp only [hw, hc, ↓reduceDIte, zero_mul]
    have hframe : ∑ j, w j * D.e i (ν j) = ∑ l, y' (Sum.inl l) * D.e i (h l) := by
      refine Finset.sum_bij_ne_zero (fun j _ hj => emb ⟨j.val, hlt j hj⟩)
        (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a1 _ h1 a2 _ h2 heq
        have := emb.injective heq
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · intro b _ hb
        have hbS : b ∈ S := by
          rw [hS, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, left_ne_zero_of_mul hb⟩
        have hbr : b ∈ Set.range emb := by
          rw [hemb, Finset.range_orderEmbOfFin]; exact hbS
        obtain ⟨t, ht⟩ := hbr
        have htr : t.val < D.r := lt_of_lt_of_le t.isLt hScard
        refine ⟨⟨t.val, htr⟩, Finset.mem_univ _, ?_, ?_⟩
        · rw [hwν ⟨t.val, htr⟩ t.isLt]
          simpa [ht] using hb
        · simp [ht]
      · intro a _ ha
        exact hwν a (hlt a ha)
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hframe]
    have := hy'exact i
    rw [Fintype.sum_sum_type] at this
    simp only [hP, Sum.elim_inl, Sum.elim_inr, hy'res] at this
    exact this

end KData

end TWisePerm
