import TWisePerm.PermBasis

/-!
# The canonical signed designs integrate `W_t²` and `W_t` exactly

Products of two `t`-indicators depend only on the values of `π` on at most `min(2t, n)` points, so
they are combinations of `s`-indicators with `s = min(2t, n)`; the canonical signed design
`θ^{(s)}` of `CanonicalSigned` integrates every `s`-indicator exactly.
-/

namespace TWisePerm

open Finset Equiv CanonicalSigned

lemma ind_eq_ite' {n s : ℕ} (a b : Fin s ↪ Fin n) (π : Perm (Fin n)) :
    ind a b π = if a.trans π.toEmbedding = b then 1 else 0 := by
  unfold ind
  by_cases h : ∀ i, π (a i) = b i
  · have h' : a.trans π.toEmbedding = b := by
      ext i
      simp [h]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : a.trans π.toEmbedding ≠ b := by
      rintro rfl
      exact h (fun i => by simp)
    rw [ite_eq_right h, ite_eq_right h']

/-- `∑_π θ^{(s)}_π 1[π(c) = d] = 1`. -/
lemma theta_sum_ind {n s : ℕ} (hsn : s ≤ n) (c d : Fin s ↪ Fin n) :
    ∑ π, (theta n s π : ℝ) * ind c d π = 1 := by
  have h := thm_jm_signed_exact hsn c d
  have h2 : ∑ π, (theta n s π : ℝ) * ind c d π = ∑ π ∈ extPerm c d, (theta n s π : ℝ) := by
    rw [extPerm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro π _
    unfold ind
    split_ifs <;> simp
  rw [h2]
  exact_mod_cast h

/-- Linearity of the exactness identity. -/
lemma theta_exact_sum {n s : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (F : ι → Perm (Fin n) → ℝ)
    (h : ∀ k ∈ S, ∑ π, (theta n s π : ℝ) * F k π = (n.descFactorial s : ℝ) * avg (F k)) :
    ∑ π, (theta n s π : ℝ) * ∑ k ∈ S, w k * F k π =
      (n.descFactorial s : ℝ) * avg (fun π => ∑ k ∈ S, w k * F k π) := by
  rw [KData.avg_sum]
  simp_rw [KData.avg_mul_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have : ∑ π, (theta n s π : ℝ) * (w k * F k π) = w k * ∑ π, (theta n s π : ℝ) * F k π := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    ring
  rw [this, h k hk]
  ring

/-- Key lemma: functions of `π ∘ c` are integrated exactly by `θ^{(s)}`. -/
lemma theta_exact_of_factor {n s : ℕ} (hsn : s ≤ n) (c : Fin s ↪ Fin n)
    (F : Perm (Fin n) → ℝ) (G : (Fin s ↪ Fin n) → ℝ)
    (hF : ∀ π, F π = G (c.trans π.toEmbedding)) :
    ∑ π, (theta n s π : ℝ) * F π = (n.descFactorial s : ℝ) * avg F := by
  have hdec : ∀ π, F π = ∑ d ∈ Finset.univ, G d * ind c d π := by
    intro π
    simp_rw [ind_eq_ite', mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    exact hF π
  have hD : (n.descFactorial s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hsn).ne'
  have hfun : F = fun π => ∑ d ∈ Finset.univ, G d * ind c d π := funext hdec
  rw [hfun]
  apply theta_exact_sum
  intro d _
  rw [theta_sum_ind hsn, avg_ind hsn]
  field_simp

/-- A `t`-indicator depends only on `π ∘ c` when the range of `c` contains that of `a`. -/
lemma ind_factor {n s t : ℕ} (c : Fin s ↪ Fin n) (a b : Fin t ↪ Fin n)
    (ha : ∀ i, ∃ j, c j = a i) :
    ∃ G : (Fin s ↪ Fin n) → ℝ, ∀ π, ind a b π = G (c.trans π.toEmbedding) := by
  choose ia hia using ha
  refine ⟨fun d => if ∀ i, d (ia i) = b i then 1 else 0, fun π => ?_⟩
  simp only [ind, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hia]

/-- An embedding `Fin (min (2t) n) ↪ Fin n` whose range contains the ranges of `a` and `a'`. -/
lemma exists_cover {n t : ℕ} (a a' : Fin t ↪ Fin n) :
    ∃ c : Fin (min (2 * t) n) ↪ Fin n, (∀ i, ∃ j, c j = a i) ∧ (∀ i, ∃ j, c j = a' i) := by
  set S : Finset (Fin n) := Finset.univ.map a ∪ Finset.univ.map a' with hS
  have hcard : S.card ≤ min (2 * t) n := by
    refine le_min ?_ ?_
    · calc S.card ≤ (Finset.univ.map a).card + (Finset.univ.map a').card :=
            Finset.card_union_le _ _
        _ = 2 * t := by simp; ring
    · simpa using Finset.card_le_univ S
  obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hcard
    (by simp)
  refine ⟨(T.orderEmbOfFin hT).toEmbedding, ?_, ?_⟩
  · intro i
    have hmem : a i ∈ T := hST (by simp [hS])
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin T hT] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩
  · intro i
    have hmem : a' i ∈ T := hST (by simp [hS])
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin T hT] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hj⟩

/-- Products of two `t`-indicators are integrated exactly by `θ^{(min (2t) n)}`. -/
lemma theta_ind_mul {n t : ℕ} (p q : (Fin t ↪ Fin n) × (Fin t ↪ Fin n)) :
    ∑ π, (theta n (min (2 * t) n) π : ℝ) * (ind p.1 p.2 π * ind q.1 q.2 π) =
      (n.descFactorial (min (2 * t) n) : ℝ) * avg (fun π => ind p.1 p.2 π * ind q.1 q.2 π) := by
  obtain ⟨c, hca, hca'⟩ := exists_cover p.1 q.1
  obtain ⟨G₁, hG₁⟩ := ind_factor c p.1 p.2 hca
  obtain ⟨G₂, hG₂⟩ := ind_factor c q.1 q.2 hca'
  exact theta_exact_of_factor (min_le_right _ _) c _ (fun d => G₁ d * G₂ d)
    (fun π => by rw [hG₁, hG₂])

theorem theta_e_mul {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (i j : Fin (rt n t)) :
    ∑ π, (theta n (min (2 * t) n) π : ℝ) * ((permKData n t htn).e i π * (permKData n t htn).e j π)
      = (n.descFactorial (min (2 * t) n) : ℝ) * (if i = j then 1 else 0) := by
  show ∑ π, (theta n (min (2 * t) n) π : ℝ) * (ecoord n t i π * ecoord n t j π) = _
  rw [← ecoord_ortho n t i j]
  obtain ⟨c₁, hc₁⟩ := ecoord_comb n t i
  obtain ⟨c₂, hc₂⟩ := ecoord_comb n t j
  have hprod : ∀ π, ecoord n t i π * ecoord n t j π =
      ∑ k ∈ (Finset.univ : Finset (((Fin t ↪ Fin n) × (Fin t ↪ Fin n)) ×
        ((Fin t ↪ Fin n) × (Fin t ↪ Fin n)))), (c₁ k.1 * c₂ k.2) *
        (ind k.1.1 k.1.2 π * ind k.2.1 k.2.2 π) := by
    intro π
    rw [hc₁, hc₂, Finset.sum_mul_sum, eq_comm]
    refine (Fintype.sum_prod_type'
      (fun p q => c₁ p * c₂ q * (ind p.1 p.2 π * ind q.1 q.2 π))).trans ?_
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have h := theta_exact_sum (s := min (2 * t) n) (Finset.univ :
      Finset (((Fin t ↪ Fin n) × (Fin t ↪ Fin n)) × ((Fin t ↪ Fin n) × (Fin t ↪ Fin n))))
    (fun k => c₁ k.1 * c₂ k.2) (fun k π => ind k.1.1 k.1.2 π * ind k.2.1 k.2.2 π)
    (fun k _ => theta_ind_mul k.1 k.2)
  simp_rw [hprod]
  exact h

theorem theta_e {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (i : Fin (rt n t)) :
    ∑ π, (theta n t π : ℝ) * (permKData n t htn).e i π
      = (n.descFactorial t : ℝ) * (permKData n t htn).xbar i := by
  show ∑ π, (theta n t π : ℝ) * ecoord n t i π = (n.descFactorial t : ℝ) * avg (ecoord n t i)
  obtain ⟨c, hc⟩ := ecoord_comb n t i
  have hfun : ecoord n t i = fun π => ∑ p ∈ Finset.univ, c p * ind p.1 p.2 π := funext hc
  rw [hfun]
  apply theta_exact_sum
  intro p _
  have hD : (n.descFactorial t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr htn).ne'
  rw [theta_sum_ind htn, avg_ind htn]
  field_simp

end TWisePerm
