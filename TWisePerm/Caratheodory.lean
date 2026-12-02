import TWisePerm.Setting
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Carathéodory-type reduction inside a box

Moving a coefficient vector along linear dependences of the vectors it weights, while staying in a
box `[lo, hi]` on a set `F` of movable indices, until at most `r` movable coordinates lie strictly
inside `(lo, hi)`. Coordinates that start on the boundary of the box (or outside `F`) never move.
This is used twice: for support compression (Lemma 3.3) and before rounding (Lemma 4.1).
-/

namespace TWisePerm

open Finset

/-- **Box Carathéodory reduction.** -/
theorem exists_box_reduction {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (vec : ι → Fin r → ℝ) (F : Finset ι) (lo hi : ℝ) (y : ι → ℝ)
    (hy : ∀ k ∈ F, lo ≤ y k ∧ y k ≤ hi) :
    ∃ y' : ι → ℝ,
      (∀ k, k ∉ F → y' k = y k) ∧
      (∀ k ∈ F, lo ≤ y' k ∧ y' k ≤ hi) ∧
      (∀ k, ¬ (lo < y k ∧ y k < hi) → y' k = y k) ∧
      (∑ k, y' k • vec k = ∑ k, y k • vec k) ∧
      (F.filter (fun k => lo < y' k ∧ y' k < hi)).card ≤ r := by
  classical
  suffices H : ∀ n, ∀ y : ι → ℝ, (∀ k ∈ F, lo ≤ y k ∧ y k ≤ hi) →
      (F.filter (fun k => lo < y k ∧ y k < hi)).card = n →
      ∃ y' : ι → ℝ,
        (∀ k, k ∉ F → y' k = y k) ∧
        (∀ k ∈ F, lo ≤ y' k ∧ y' k ≤ hi) ∧
        (∀ k, ¬ (lo < y k ∧ y k < hi) → y' k = y k) ∧
        (∑ k, y' k • vec k = ∑ k, y k • vec k) ∧
        (F.filter (fun k => lo < y' k ∧ y' k < hi)).card ≤ r from H _ y hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy hn
  by_cases hle : n ≤ r
  · exact ⟨y, fun _ _ => rfl, hy, fun _ _ => rfl, rfl, hn ▸ hle⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset ι, J = F.filter (fun k => lo < y k ∧ y k < hi) := ⟨_, rfl⟩
  rw [← hJ] at hn
  have hJmem : ∀ k, k ∈ J ↔ k ∈ F ∧ lo < y k ∧ y k < hi := fun k => by simp [hJ]
  -- a nontrivial linear relation among the vectors indexed by `J`
  have hnli : ¬ LinearIndependent ℝ (fun j : J => vec j) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
    omega
  obtain ⟨g, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  obtain ⟨δ, hδ⟩ : ∃ δ : ι → ℝ, δ = fun k => if h : k ∈ J then g ⟨k, h⟩ else 0 := ⟨_, rfl⟩
  have hδout : ∀ k, k ∉ J → δ k = 0 := fun k hk => by simp [hδ, hk]
  have hδsum : ∑ k, δ k • vec k = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by rw [hδout k hk, zero_smul]),
      ← Finset.sum_coe_sort J]
    rw [← hg]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [hδ, j.2]
  -- the step length
  obtain ⟨P, hP⟩ : ∃ P : Finset ι, P = J.filter (fun k => δ k ≠ 0) := ⟨_, rfl⟩
  have hPmem : ∀ k, k ∈ P ↔ k ∈ J ∧ δ k ≠ 0 := fun k => by simp [hP]
  have hPne : P.Nonempty := ⟨j0, (hPmem j0).2 ⟨j0.2, by simpa [hδ, j0.2] using hj0⟩⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ι → ℝ,
      τ = fun k => if 0 < δ k then (hi - y k) / δ k else (lo - y k) / δ k := ⟨_, rfl⟩
  have hτpos : ∀ k ∈ P, 0 < τ k := by
    intro k hk
    obtain ⟨hkJ, hδk⟩ := (hPmem k).1 hk
    obtain ⟨-, hlo, hhi⟩ := (hJmem k).1 hkJ
    rw [hτ]
    dsimp only
    split_ifs with h
    · exact div_pos (by linarith) h
    · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.1 h) hδk)
  have hτmul : ∀ k ∈ P, τ k * δ k = if 0 < δ k then hi - y k else lo - y k := by
    intro k hk
    have hδk := ((hPmem k).1 hk).2
    rw [hτ]
    dsimp only
    split_ifs <;> exact div_mul_cancel₀ _ hδk
  obtain ⟨k0, hk0, hmin⟩ := P.exists_min_image τ hPne
  set lam := τ k0 with hlam
  have hlam0 : 0 < lam := hτpos k0 hk0
  obtain ⟨y1, hy1⟩ : ∃ y1 : ι → ℝ, y1 = fun k => y k + lam * δ k := ⟨_, rfl⟩
  have hy1k : ∀ k, y1 k = y k + lam * δ k := fun k => by rw [hy1]
  have hy1out : ∀ k, k ∉ J → y1 k = y k := fun k hk => by rw [hy1k, hδout k hk]; ring
  -- coordinates stay in the box
  have hbox1 : ∀ k ∈ F, lo ≤ y1 k ∧ y1 k ≤ hi := by
    intro k hkF
    by_cases hkP : k ∈ P
    · obtain ⟨hkJ, hδk⟩ := (hPmem k).1 hkP
      obtain ⟨-, hlo, hhi⟩ := (hJmem k).1 hkJ
      have hle := hmin k hkP
      have hm := hτmul k hkP
      rw [hy1k]
      split_ifs at hm with h
      · have : lam * δ k ≤ τ k * δ k := mul_le_mul_of_nonneg_right hle h.le
        constructor <;> nlinarith
      · have hneg : δ k < 0 := lt_of_le_of_ne (not_lt.1 h) hδk
        have : τ k * δ k ≤ lam * δ k := mul_le_mul_of_nonpos_right hle hneg.le
        constructor <;> nlinarith
    · have hδk : δ k = 0 := by
        by_cases hkJ : k ∈ J
        · by_contra h; exact hkP ((hPmem k).2 ⟨hkJ, h⟩)
        · exact hδout k hkJ
      rw [hy1k, hδk, mul_zero, add_zero]; exact hy k hkF
  -- the minimizing coordinate hits the boundary
  have hk0J : k0 ∈ J := ((hPmem k0).1 hk0).1
  have hk0bd : ¬ (lo < y1 k0 ∧ y1 k0 < hi) := by
    have hm := hτmul k0 hk0
    rw [hy1k, ← hlam] at *
    split_ifs at hm with h
    · rintro ⟨-, h2⟩; linarith
    · rintro ⟨h1, -⟩; linarith
  -- the sum is unchanged
  have hsum1 : ∑ k, y1 k • vec k = ∑ k, y k • vec k := by
    simp only [hy1k, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hδsum,
      smul_zero, add_zero]
  -- the number of interior coordinates drops
  have hsub : F.filter (fun k => lo < y1 k ∧ y1 k < hi) ⊆ J := by
    intro k hk
    rw [Finset.mem_filter] at hk
    by_contra hkJ
    rw [hy1out k hkJ] at hk
    exact hkJ ((hJmem k).2 hk)
  have hlt : (F.filter (fun k => lo < y1 k ∧ y1 k < hi)).card < n := by
    rw [← hn]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨k0, hk0J, ?_⟩)
    rw [Finset.mem_filter]
    exact fun h => hk0bd h.2
  obtain ⟨y2, h2out, h2box, h2fix, h2sum, h2card⟩ := ih _ hlt y1 hbox1 rfl
  refine ⟨y2, fun k hk => ?_, h2box, fun k hk => ?_, h2sum.trans hsum1, h2card⟩
  · have hkJ : k ∉ J := fun h => hk ((hJmem k).1 h).1
    rw [h2out k hk, hy1out k hkJ]
  · have hkJ : k ∉ J := fun h => hk ((hJmem k).1 h).2
    have := hy1out k hkJ
    rw [h2fix k (by rw [this]; exact hk), this]

end TWisePerm
