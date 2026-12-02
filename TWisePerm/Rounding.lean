import TWisePerm.Caratheodory
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Rounding with error controlled by dimension (Lemma 4.1 of the paper)
-/

namespace TWisePerm

open Finset

/-- **Bernoulli rounding by conditional expectations.** For coordinates `y k ∈ [0,1]` on a finite
set `T`, some choice `z k ∈ {0,1}` makes the squared norm of `∑ (z k - y k) • vec k` at most its
expectation under independent Bernoulli(`y k`) choices. -/
theorem exists_bernoulli {ι : Type*} [DecidableEq ι] {r : ℕ} (vec : ι → Fin r → ℝ)
    (T : Finset ι) (y : ι → ℝ) (hy : ∀ k ∈ T, 0 ≤ y k ∧ y k ≤ 1) :
    ∃ z : ι → ℝ, (∀ k ∈ T, z k = 0 ∨ z k = 1) ∧
      ∑ i, (∑ k ∈ T, (z k - y k) * vec k i) ^ 2 ≤
        ∑ k ∈ T, y k * (1 - y k) * ∑ i, vec k i ^ 2 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert k T hk ih =>
    obtain ⟨z', hz'01, hz'⟩ := ih (fun l hl => hy l (Finset.mem_insert_of_mem hl))
    obtain ⟨hy0, hy1⟩ := hy k (Finset.mem_insert_self k T)
    set a : Fin r → ℝ := fun i => ∑ l ∈ T, (z' l - y l) * vec l i with ha
    set A := ∑ i, a i ^ 2 with hA
    set B := ∑ i, a i * vec k i with hB
    set V := ∑ i, vec k i ^ 2 with hV
    have expand : ∀ c : ℝ, ∑ i, (c * vec k i + a i) ^ 2 = c ^ 2 * V + 2 * c * B + A := by
      intro c
      rw [hA, hB, hV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_); ring
    have hV0 : 0 ≤ V := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have key : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
        ∑ i, ((c - y k) * vec k i + a i) ^ 2 ≤ A + y k * (1 - y k) * V := by
      rcases le_total ((1 - y k) ^ 2 * V + 2 * (1 - y k) * B)
          ((0 - y k) ^ 2 * V + 2 * (0 - y k) * B) with h | h
      · refine ⟨1, Or.inr rfl, ?_⟩
        rw [expand]
        nlinarith [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 h)]
      · refine ⟨0, Or.inl rfl, ?_⟩
        rw [expand]
        nlinarith [mul_nonneg hy0 (sub_nonneg.2 h)]
    obtain ⟨c, hc01, hc⟩ := key
    refine ⟨Function.update z' k c, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · simpa using hc01
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hk)]
        exact hz'01 l hl
    · have hT : ∀ i, ∑ l ∈ T, (Function.update z' k c l - y l) * vec l i = a i := by
        intro i
        refine Finset.sum_congr rfl (fun l hl => ?_)
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hk)]
      simp only [Finset.sum_insert hk, Function.update_self, hT]
      calc ∑ i, ((c - y k) * vec k i + a i) ^ 2 ≤ A + y k * (1 - y k) * V := hc
        _ ≤ y k * (1 - y k) * V + ∑ l ∈ T, y l * (1 - y l) * ∑ i, vec l i ^ 2 := by
          linarith [hz']

namespace KData

variable {X : Type*} [Fintype X] (D : KData X)

/-- **Rounding lemma.** Every rational/real vector `v` on an indexed list of points can be rounded
coordinatewise to `⌊v⌋` or `⌊v⌋ + 1` (exactly to `v` where `v` is an integer) so that every
kernel evaluation of the error is at most `r^{3/2}/2` in absolute value. -/
theorem exists_rounding {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → X) (v : ι → ℝ) :
    ∃ b : ι → ℤ,
      (∀ k, ⌊v k⌋ ≤ b k ∧ b k ≤ ⌊v k⌋ + 1) ∧
      (∀ k, v k = ⌊v k⌋ → b k = ⌊v k⌋) ∧
      ∀ g : X, (∑ k, (v k - b k) * D.K g (p k)) ^ 2 ≤ (D.r : ℝ) ^ 3 / 4 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : ι → ℝ, ∀ k, y k = v k - ⌊v k⌋ := ⟨fun k => v k - ⌊v k⌋, fun k => rfl⟩
  have hy01 : ∀ k, 0 ≤ y k ∧ y k < 1 := fun k => by
    rw [hy, Int.self_sub_floor]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨y', -, hbox, hfix, hsum, hcard⟩ :=
    exists_box_reduction (fun k i => D.e i (p k)) Finset.univ 0 1 y
      (fun k _ => ⟨(hy01 k).1, (hy01 k).2.le⟩)
  obtain ⟨T, hT⟩ : ∃ T : Finset ι, T = Finset.univ.filter (fun k => 0 < y' k ∧ y' k < 1) :=
    ⟨_, rfl⟩
  rw [← hT] at hcard
  have hTmem : ∀ k, k ∈ T ↔ 0 < y' k ∧ y' k < 1 := fun k => by simp [hT]
  obtain ⟨z, hz01, hz⟩ := exists_bernoulli (fun k i => D.e i (p k)) T y'
    (fun k _ => hbox k (Finset.mem_univ k))
  obtain ⟨f, hf⟩ : ∃ f : ι → ℝ, ∀ k, f k = if k ∈ T then z k else y' k := ⟨_, fun k => rfl⟩
  have hf01 : ∀ k, f k = 0 ∨ f k = 1 := by
    intro k
    by_cases hk : k ∈ T
    · rw [hf, ite_eq_left hk]; exact hz01 k hk
    · rw [hf, ite_eq_right hk]
      have hkT : ¬ (0 < y' k ∧ y' k < 1) := fun h => hk ((hTmem k).2 h)
      obtain ⟨h0, h1⟩ := hbox k (Finset.mem_univ k)
      rcases h0.lt_or_eq with h0 | h0
      · right; by_contra hne; exact hkT ⟨h0, lt_of_le_of_ne h1 hne⟩
      · left; exact h0.symm
  obtain ⟨b, hb⟩ : ∃ b : ι → ℤ, ∀ k, b k = ⌊v k⌋ + if f k = 1 then 1 else 0 :=
    ⟨_, fun k => rfl⟩
  have hbf : ∀ k, ((b k : ℤ) : ℝ) = ⌊v k⌋ + f k := by
    intro k
    rcases hf01 k with h | h
    · simp [hb, h]
    · simp [hb, h]
  have hdiff : ∀ k, v k - b k = y k - f k := by
    intro k; rw [hbf, hy]; ring
  have hsumi : ∀ i, ∑ k, y' k * D.e i (p k) = ∑ k, y k * D.e i (p k) := by
    intro i
    have := congrFun hsum i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hw : ∀ i, ∑ k, (v k - b k) * D.e i (p k) = -(∑ k ∈ T, (z k - y' k) * D.e i (p k)) := by
    intro i
    have h1 : ∑ k, (v k - b k) * D.e i (p k) = ∑ k, (y' k - f k) * D.e i (p k) := by
      have e1 : ∑ k, (y' k - f k) * D.e i (p k) =
          ∑ k, y' k * D.e i (p k) - ∑ k, f k * D.e i (p k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [e1, hsumi, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hdiff]; ring
    have h2 : ∑ k, (y' k - f k) * D.e i (p k) = ∑ k ∈ T, (y' k - z k) * D.e i (p k) := by
      symm
      rw [show ∑ k ∈ T, (y' k - z k) * D.e i (p k) = ∑ k ∈ T, (y' k - f k) * D.e i (p k) from
        Finset.sum_congr rfl (fun k hk => by rw [hf, ite_eq_left hk])]
      exact Finset.sum_subset (Finset.subset_univ T) (fun k _ hk => by rw [hf, ite_eq_right hk]; ring)
    rw [h1, h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hS : ∑ i, (∑ k, (v k - b k) * D.e i (p k)) ^ 2 ≤ (D.r : ℝ) ^ 2 / 4 := by
    simp only [hw, neg_sq]
    refine hz.trans ?_
    simp only [D.diag]
    have hr : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
    calc ∑ k ∈ T, y' k * (1 - y' k) * (D.r : ℝ) ≤ ∑ k ∈ T, (D.r : ℝ) / 4 := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          nlinarith [mul_nonneg hr (sq_nonneg (y' k - 1 / 2))]
      _ = T.card * ((D.r : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D.r * ((D.r : ℝ) / 4) := by
          gcongr
      _ = _ := by ring
  refine ⟨b, fun k => ?_, fun k hk => ?_, fun g => ?_⟩
  · rw [hb]; split_ifs <;> omega
  · have hyk : y k = 0 := by rw [hy, ← hk]; ring
    have hy'k : y' k = 0 := by rw [hfix k (by rw [hyk]; norm_num), hyk]
    have hkT : k ∉ T := fun h => by rw [hTmem, hy'k] at h; exact lt_irrefl _ h.1
    have hfk : f k = 0 := by rw [hf, ite_eq_right hkT, hy'k]
    rw [hb, ite_eq_right (by rw [hfk]; norm_num)]; simp
  · have hK : ∑ k, (v k - b k) * D.K g (p k) =
        ∑ i, D.e i g * ∑ k, (v k - b k) * D.e i (p k) := by
      simp only [K, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
    rw [hK]
    calc _ ≤ (∑ i, D.e i g ^ 2) * ∑ i, (∑ k, (v k - b k) * D.e i (p k)) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ D.r * ((D.r : ℝ) ^ 2 / 4) := by
          rw [D.diag]; exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
      _ = _ := by ring

end KData

end TWisePerm
