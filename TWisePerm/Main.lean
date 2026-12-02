import TWisePerm.Repair
import TWisePerm.PermIntegral
import TWisePerm.PermSigned

/-!
# Exact `t`-wise independent permutation families of size `n^{O(t)}` (Theorem 1.1)
-/

namespace TWisePerm

open Finset Equiv CanonicalSigned

/-- A family (multiset) of permutations is `t`-wise independent if every `t`-tuple of distinct
points is mapped to every `t`-tuple of distinct points by exactly a `1/(n)_t` fraction of it. -/
def IsTWiseIndependent {n : ℕ} (t : ℕ) (F : Multiset (Perm (Fin n))) : Prop :=
  ∀ a b : Fin t ↪ Fin n,
    (F.filter (fun π => ∀ i, π (a i) = b i)).card * n.descFactorial t = Multiset.card F

/-- Card of a filter of a finite sum of multisets. -/
lemma card_filter_finset_sum {ι α : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Multiset α)
    (P : α → Prop) [DecidablePred P] :
    Multiset.card ((∑ i ∈ s, f i).filter P) = ∑ i ∈ s, Multiset.card ((f i).filter P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Multiset.filter_add, Multiset.card_add, ih,
      Finset.sum_insert hx]

lemma card_filter_replicate {α : Type*} (k : ℕ) (x : α) (P : α → Prop) [DecidablePred P] :
    Multiset.card ((Multiset.replicate k x).filter P) = if P x then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons]
    split_ifs with h <;> simp_all

/-- The multiset with multiplicities `c`. -/
noncomputable def ofCounts {n : ℕ} (c : Perm (Fin n) → ℕ) : Multiset (Perm (Fin n)) :=
  ∑ π, Multiset.replicate (c π) π

lemma card_ofCounts {n : ℕ} (c : Perm (Fin n) → ℕ) : Multiset.card (ofCounts c) = ∑ π, c π := by
  simp [ofCounts, Multiset.card_sum]

lemma card_filter_ofCounts {n t : ℕ} (c : Perm (Fin n) → ℕ) (a b : Fin t ↪ Fin n) :
    Multiset.card ((ofCounts c).filter (fun π => ∀ i, π (a i) = b i)) =
      ∑ π ∈ extPerm a b, c π := by
  rw [ofCounts, card_filter_finset_sum]
  simp only [card_filter_replicate, extPerm]
  rw [Finset.sum_filter]

lemma mem_ofCounts {n : ℕ} {c : Perm (Fin n) → ℕ} {π : Perm (Fin n)} (h : π ∈ ofCounts c) :
    c π ≠ 0 := by
  rw [ofCounts, Multiset.mem_sum] at h
  obtain ⟨σ, -, hσ⟩ := h
  rw [Multiset.mem_replicate] at hσ
  rw [hσ.2]; exact hσ.1

/-- Turning exact counts into a `t`-wise independent family. -/
lemma isTWise_ofCounts {n t : ℕ} (c : Perm (Fin n) → ℕ) (M : ℕ)
    (hcount : ∀ a b : Fin t ↪ Fin n, (∑ π ∈ extPerm a b, c π) * n.descFactorial t = M)
    (htot : ∑ π, c π = M) :
    IsTWiseIndependent t (ofCounts c) ∧ Multiset.card (ofCounts c) = M := by
  refine ⟨fun a b => ?_, by rw [card_ofCounts, htot]⟩
  rw [card_filter_ofCounts, hcount a b, card_ofCounts, htot]

/-- Exactness of the counts on `W_t` gives exact `t`-tuple counts. -/
lemma counts_of_exact {n t : ℕ} (htn : t ≤ n) (c : Perm (Fin n) → ℕ) (M : ℕ)
    (hex : ∀ i, ∑ x, (c x : ℝ) * (permKData n t htn).e i x = (M : ℝ) * (permKData n t htn).xbar i) :
    (∀ a b : Fin t ↪ Fin n, (∑ π ∈ extPerm a b, c π) * n.descFactorial t = M) ∧
      ∑ π, c π = M := by
  have hex' : ∀ i : Fin (rt n t), ∑ x, (c x : ℝ) * ecoord n t i x = (M : ℝ) * avg (ecoord n t i) :=
    hex
  have hone : ∀ x, ∑ i : Fin (rt n t), avg (ecoord n t i) * ecoord n t i x = 1 :=
    (permKData n t htn).one_eq_comb_xbar
  have hNt : (0 : ℝ) < n.descFactorial t := by exact_mod_cast Nat.descFactorial_pos.mpr htn
  have hcomb : ∀ coef : Fin (rt n t) → ℝ,
      ∑ x, (c x : ℝ) * ∑ i, coef i * ecoord n t i x =
        (M : ℝ) * avg (fun x => ∑ i, coef i * ecoord n t i x) := by
    intro coef
    have h1 : ∀ x, (c x : ℝ) * ∑ i, coef i * ecoord n t i x =
        ∑ i, coef i * ((c x : ℝ) * ecoord n t i x) := by
      intro x; rw [Finset.mul_sum]; congr 1; funext i; ring
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hex', KData.avg_sum, KData.avg_mul_left]
    rw [Finset.mul_sum]; congr 1; funext i; ring
  constructor
  · intro a b
    obtain ⟨coef, hcoef⟩ := ind_comb a b
    have h1 : ((∑ π ∈ extPerm a b, c π : ℕ) : ℝ) = ∑ x, (c x : ℝ) * ind a b x := by
      push_cast
      rw [extPerm, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [ind]; split_ifs <;> simp
    have h2 : ∑ x, (c x : ℝ) * ind a b x = (M : ℝ) / n.descFactorial t := by
      have e1 : ∑ x, (c x : ℝ) * ind a b x = ∑ x, (c x : ℝ) * ∑ i, coef i * ecoord n t i x := by
        refine Finset.sum_congr rfl (fun x _ => ?_); rw [hcoef x]
      have e2 : avg (fun x => ∑ i, coef i * ecoord n t i x) = avg (ind a b) := by
        congr 1; funext x; rw [hcoef x]
      rw [e1, hcomb, e2, avg_ind htn]; ring
    have h3 : ((∑ π ∈ extPerm a b, c π : ℕ) : ℝ) * n.descFactorial t = M := by
      rw [h1, h2]; field_simp
    exact_mod_cast h3
  · have h1 : ∀ x, (c x : ℝ) = (c x : ℝ) * ∑ i, avg (ecoord n t i) * ecoord n t i x := by
      intro x; rw [hone, mul_one]
    have h2 : ((∑ π, c π : ℕ) : ℝ) = M := by
      push_cast
      rw [Finset.sum_congr rfl (fun x _ => h1 x), hcomb]
      have : (fun x => ∑ i, avg (ecoord n t i) * ecoord n t i x) = fun _ => (1 : ℝ) := funext hone
      rw [this, KData.avg_const, mul_one]
    exact_mod_cast h2

/-- The case `t = 1`: cyclic shifts. -/
lemma main_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (Perm (Fin n)), S.card ≤ n ^ (4 * 1) + n ^ (2 * 1) ∧
      (∀ M : ℕ, 2 * n ^ (9 * 1) ≤ M → n.descFactorial 1 ∣ M →
        ∃ F : Multiset (Perm (Fin n)), IsTWiseIndependent 1 F ∧
          Multiset.card F = M ∧ ∀ π ∈ F, π ∈ S) ∧
      (∃ F : Multiset (Perm (Fin n)), IsTWiseIndependent 1 F ∧
          0 < Multiset.card F ∧ Multiset.card F < 2 * n ^ (9 * 1) ∧ ∀ π ∈ F, π ∈ S) := by
  have : NeZero n := ⟨by omega⟩
  let σ : Fin n → Perm (Fin n) := fun k => Equiv.addRight k
  have hσinj : Function.Injective σ := by
    intro k l h
    have := congrArg (fun π : Perm (Fin n) => π 0) h
    simpa [σ] using this
  let S : Finset (Perm (Fin n)) := Finset.univ.image σ
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hσinj, Finset.card_univ, Fintype.card_fin]
  -- counts: m on each shift
  have key : ∀ m : ℕ, ∀ a b : Fin 1 ↪ Fin n,
      (∑ π ∈ extPerm a b, (if π ∈ S then m else 0)) = m := by
    intro m a b
    have : (extPerm a b).filter (fun π => π ∈ S) = {σ (b 0 - a 0)} := by
      ext π
      simp only [Finset.mem_filter, extPerm, Finset.mem_univ, true_and, Finset.mem_singleton, S,
        Finset.mem_image]
      constructor
      · rintro ⟨hπ, k, rfl⟩
        have h0 := hπ 0
        simp only [σ, Equiv.coe_addRight] at h0
        congr 1
        rw [← h0]; abel
      · rintro rfl
        refine ⟨fun i => ?_, _, rfl⟩
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp [σ]
    rw [← Finset.sum_filter, this, Finset.sum_singleton]
  have tot : ∀ m : ℕ, (∑ π, (if π ∈ S then m else 0)) = n * m := by
    intro m
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      hScard, smul_eq_mul]
  have build : ∀ m : ℕ, IsTWiseIndependent 1 (ofCounts (fun π => if π ∈ S then m else 0)) ∧
      Multiset.card (ofCounts (fun π => if π ∈ S then m else 0)) = n * m := by
    intro m
    refine isTWise_ofCounts _ (n * m) (fun a b => ?_) (tot m)
    rw [key, Nat.descFactorial_one]; ring
  have supp : ∀ m : ℕ, ∀ π ∈ ofCounts (fun π => if π ∈ S then m else 0), π ∈ S := by
    intro m π hπ
    have := mem_ofCounts hπ
    by_contra h
    simp [h] at this
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hScard]
    have : n ≤ n ^ (4 * 1) := by
      simpa using Nat.le_self_pow (by norm_num : 4 ≠ 0) n
    omega
  · intro M _ hM
    rw [Nat.descFactorial_one] at hM
    obtain ⟨m, rfl⟩ := hM
    exact ⟨_, (build m).1, (build m).2, supp m⟩
  · refine ⟨_, (build 1).1, ?_, ?_, supp 1⟩
    · rw [(build 1).2]; omega
    · rw [(build 1).2, mul_one]
      have : n ≤ n ^ (9 * 1) := by simpa using Nat.le_self_pow (by norm_num : 9 ≠ 0) n
      omega

/-- `2 B ≤ x^3` for the rounding constant `B = ⌊√(r³/4)⌋` when `r ≤ x²`. -/
lemma two_repairB_le {r x : ℕ} (hr : r ≤ x ^ 2) : 2 * repairB r ≤ x ^ 3 := by
  have h1 : repairB r * repairB r ≤ r ^ 3 / 4 := Nat.sqrt_le _
  have h2 : (2 * repairB r) * (2 * repairB r) ≤ r ^ 3 := by
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mp h1
    nlinarith
  have h3 : r ^ 3 ≤ (x ^ 2) ^ 3 := Nat.pow_le_pow_left hr 3
  have h4 : (2 * repairB r) * (2 * repairB r) ≤ x ^ 3 * x ^ 3 := by
    calc (2 * repairB r) * (2 * repairB r) ≤ r ^ 3 := h2
      _ ≤ (x ^ 2) ^ 3 := h3
      _ = x ^ 3 * x ^ 3 := by ring
  exact Nat.mul_self_le_mul_self_iff.mp h4

/-- The arithmetic behind the threshold `2 n^{9t}` (with `x = n^t`). -/
lemma repair_arith {x r H A Ad L N : ℕ} (hx4 : 4 ≤ x) (hH : H ≤ x ^ 4) (hA : A ≤ x ^ 4)
    (hAd : Ad ≤ x ^ 2) (hr : r ≤ x ^ 2) (hL : L ≤ x ^ 2) :
    2 * r * repairZ H L N r A Ad + L < 2 * x ^ 9 := by
  have hB := two_repairB_le hr
  have hDq : L / N - 1 ≤ x ^ 2 :=
    le_trans (Nat.sub_le _ _) (le_trans (Nat.div_le_self _ _) hL)
  have e1 : 2 * r * (H * L) ≤ 2 * x ^ 8 := by
    calc 2 * r * (H * L) ≤ 2 * x ^ 2 * (x ^ 4 * x ^ 2) := by gcongr
      _ = 2 * x ^ 8 := by ring
  have e2 : 2 * r * (A * repairB r) ≤ x ^ 9 := by
    calc 2 * r * (A * repairB r) = r * A * (2 * repairB r) := by ring
      _ ≤ x ^ 2 * x ^ 4 * x ^ 3 := by gcongr
      _ = x ^ 9 := by ring
  have e3 : 2 * r * ((L / N - 1) * Ad) ≤ 2 * x ^ 6 := by
    calc 2 * r * ((L / N - 1) * Ad) ≤ 2 * x ^ 2 * (x ^ 2 * x ^ 2) := by gcongr
      _ = 2 * x ^ 6 := by ring
  have hZsum : 2 * r * repairZ H L N r A Ad =
      2 * r * (H * L) + 2 * r * (A * repairB r) + 2 * r * ((L / N - 1) * Ad) := by
    rw [repairZ]; ring
  have f1 : 4 * x ^ 8 ≤ x ^ 9 := by
    calc 4 * x ^ 8 ≤ x * x ^ 8 := Nat.mul_le_mul_right _ hx4
      _ = x ^ 9 := by ring
  have f2 : 16 * x ^ 6 ≤ x ^ 8 := by
    calc 16 * x ^ 6 ≤ x ^ 2 * x ^ 6 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = x ^ 8 := by ring
  have f3 : x ^ 2 ≤ x ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have f4 : 1 ≤ x ^ 6 := Nat.one_le_pow _ _ (by omega)
  omega

set_option maxHeartbeats 400000 in
/-- **Theorem 1.1 (existence and size).** One set of at most `n^{4t} + n^{2t}` permutations
carries an exact `t`-wise independent family of every size `M ≥ 2 n^{9t}` divisible by `(n)_t`,
and of some size `0 < M₀ < 2 n^{9t}`. -/
theorem main (n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) :
    ∃ S : Finset (Perm (Fin n)), S.card ≤ n ^ (4 * t) + n ^ (2 * t) ∧
      (∀ M : ℕ, 2 * n ^ (9 * t) ≤ M → n.descFactorial t ∣ M →
        ∃ F : Multiset (Perm (Fin n)), IsTWiseIndependent t F ∧
          Multiset.card F = M ∧ ∀ π ∈ F, π ∈ S) ∧
      (∃ F : Multiset (Perm (Fin n)), IsTWiseIndependent t F ∧
          0 < Multiset.card F ∧ Multiset.card F < 2 * n ^ (9 * t) ∧ ∀ π ∈ F, π ∈ S) := by
  classical
  rcases Nat.lt_or_ge t 2 with ht1 | ht2
  · obtain rfl : t = 1 := by omega
    exact main_one n (by omega)
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  set s := min (2 * t) n with hs
  have hsn : s ≤ n := min_le_right _ _
  have hts : t ≤ s := le_min (by omega) htn
  have hs1 : 1 ≤ s := by omega
  have hs2t : s ≤ 2 * t := min_le_left _ _
  obtain ⟨Kint, hK⟩ := permK_int htn
  -- the signed designs, restricted to the ball `B_s`
  have hzero : ∀ u : ℕ, u ≤ s → ∀ π, π ∉ ball n s → theta n u π = 0 := by
    intro u hu π hπ
    apply theta_eq_zero_of_gt
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hπ
    omega
  have hsum_ball : ∀ (f : Perm (Fin n) → ℝ) (u : ℕ), u ≤ s →
      ∑ k : ↥(ball n s), (theta n u k.1 : ℝ) * f k.1 = ∑ π, (theta n u π : ℝ) * f π := by
    intro f u hu
    rw [Finset.sum_coe_sort (ball n s) (fun π => (theta n u π : ℝ) * f π)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro π _ hπ
    rw [hzero u hu π hπ]; simp
  have ha : ∀ i j, ∑ k : ↥(ball n s), (theta n s k.1 : ℝ) *
      ((permKData n t htn).e i k.1 * (permKData n t htn).e j k.1) =
        (n.descFactorial s : ℝ) * (if i = j then 1 else 0) := by
    intro i j
    rw [hsum_ball (fun π => (permKData n t htn).e i π * (permKData n t htn).e j π) s le_rfl]
    exact theta_e_mul ht htn i j
  have hd : ∀ i, ∑ k : ↥(ball n s), (theta n t k.1 : ℝ) * (permKData n t htn).e i k.1 =
      (n.descFactorial t : ℝ) * (permKData n t htn).xbar i := by
    intro i
    rw [hsum_ball (fun π => (permKData n t htn).e i π) t hts]
    exact theta_e ht htn i
  have hL : 0 < n.descFactorial s := Nat.descFactorial_pos.mpr hsn
  have hN : 0 < n.descFactorial t := Nat.descFactorial_pos.mpr htn
  have hNL : n.descFactorial t ∣ n.descFactorial s := by
    rw [← Nat.descFactorial_mul_descFactorial hts]
    exact Dvd.intro_left _ rfl
  have hrep := (permKData n t htn).integer_repair (γ := ↥(ball n s)) Kint hK (fun k => k.1)
    (fun k => theta n s k.1) (fun k => theta n t k.1) (n.descFactorial s) (n.descFactorial t)
    hL hN hNL
  have hrep1 := hrep ha
  obtain ⟨S, hScard, hS⟩ := hrep1 hd
  -- size bounds, with `x = n^t`
  have hpow : ∀ k, n ^ (k * t) = (n ^ t) ^ k := fun k => by rw [← pow_mul, mul_comm]
  have hx4 : 4 ≤ n ^ t := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
      _ ≤ n ^ t := Nat.pow_le_pow_left hn2 t
  have hpow2s : n ^ (2 * s) ≤ (n ^ t) ^ 4 := by
    rw [← hpow 4]; exact Nat.pow_le_pow_right hn1 (by omega)
  have hHx : Fintype.card ↥(ball n s) ≤ (n ^ t) ^ 4 := by
    rw [Fintype.card_coe]
    exact le_trans (thm_jm_signed_ball_card_le hn1 hs1) hpow2s
  have hnorm : ∀ u : ℕ, 1 ≤ u → u ≤ s →
      ∑ k : ↥(ball n s), (theta n u k.1).natAbs ≤ n ^ (2 * u) := by
    intro u hu1 hu
    have h1 : ∑ k : ↥(ball n s), (theta n u k.1).natAbs = ∑ π, (theta n u π).natAbs := by
      rw [Finset.sum_coe_sort (ball n s) (fun π => (theta n u π).natAbs)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro π _ hπ; rw [hzero u hu π hπ]; rfl
    rw [h1]
    have h2 := thm_jm_signed_norm_le (n := n) (s := u) hn1 hu1
    have h3 : ((∑ π, (theta n u π).natAbs : ℕ) : ℤ) = ∑ π, |theta n u π| := by
      push_cast; simp
    have h4 : ((∑ π, (theta n u π).natAbs : ℕ) : ℤ) ≤ ((n ^ (2 * u) : ℕ) : ℤ) := by
      rw [h3]; push_cast; exact h2
    exact_mod_cast h4
  have hAx : ∑ k : ↥(ball n s), (theta n s k.1).natAbs ≤ (n ^ t) ^ 4 :=
    le_trans (hnorm s hs1 le_rfl) hpow2s
  have hAdx : ∑ k : ↥(ball n s), (theta n t k.1).natAbs ≤ (n ^ t) ^ 2 := by
    have := hnorm t ht hts
    rwa [hpow 2] at this
  have hrx : (permKData n t htn).r ≤ (n ^ t) ^ 2 :=
    le_trans (rt_le n t) (Nat.pow_le_pow_left (Nat.descFactorial_le_pow n t) 2)
  have hLx : n.descFactorial s ≤ (n ^ t) ^ 2 := by
    calc n.descFactorial s ≤ n ^ s := Nat.descFactorial_le_pow n s
      _ ≤ n ^ (2 * t) := Nat.pow_le_pow_right hn1 hs2t
      _ = (n ^ t) ^ 2 := hpow 2
  have hbound := repair_arith (N := n.descFactorial t) hx4 hHx hAx hAdx hrx hLx
  obtain ⟨Q, hQ, hS'⟩ : ∃ Q : ℕ, Q + n.descFactorial s < 2 * (n ^ t) ^ 9 ∧
      ∀ M : ℕ, n.descFactorial t ∣ M → Q + n.descFactorial s - n.descFactorial t ≤ M →
        ∃ c : Perm (Fin n) → ℕ, (∀ x, x ∉ S → c x = 0) ∧
          ∀ i, ∑ x, (c x : ℝ) * (permKData n t htn).e i x =
            (M : ℝ) * (permKData n t htn).xbar i :=
    ⟨_, hbound, hS⟩
  have hNL' : n.descFactorial t ≤ n.descFactorial s := Nat.le_of_dvd hL hNL
  have family : ∀ M : ℕ, n.descFactorial t ∣ M → Q + n.descFactorial s - n.descFactorial t ≤ M →
      ∃ F : Multiset (Perm (Fin n)), IsTWiseIndependent t F ∧
        Multiset.card F = M ∧ ∀ π ∈ F, π ∈ S := by
    intro M hNM hM
    obtain ⟨c, hcS, hcex⟩ := hS' M hNM hM
    obtain ⟨hcount, htot⟩ := counts_of_exact htn c M hcex
    obtain ⟨hF1, hF2⟩ := isTWise_ofCounts c M hcount htot
    refine ⟨ofCounts c, hF1, hF2, fun π hπ => ?_⟩
    by_contra hnot
    exact mem_ofCounts hπ (hcS π hnot)
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hpow 4, hpow 2]
    exact le_trans hScard (Nat.add_le_add hHx hrx)
  · intro M hM hNM
    rw [hpow 9] at hM
    exact family M hNM (by omega)
  · have h1 : Q + n.descFactorial s - n.descFactorial t <
        n.descFactorial t * ((Q + n.descFactorial s - n.descFactorial t) / n.descFactorial t + 1) :=
      Nat.lt_mul_div_succ _ hN
    have h2 : n.descFactorial t *
          ((Q + n.descFactorial s - n.descFactorial t) / n.descFactorial t + 1) ≤
        (Q + n.descFactorial s - n.descFactorial t) + n.descFactorial t := by
      rw [Nat.mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    obtain ⟨F, hF1, hF2, hF3⟩ := family _ (Dvd.intro _ rfl) h1.le
    refine ⟨F, hF1, ?_, ?_, hF3⟩
    · rw [hF2]; omega
    · rw [hF2, hpow 9]; omega

end TWisePerm
