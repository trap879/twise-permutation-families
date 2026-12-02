import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Homogeneous Polynomials, Coefficient Formulas, and Exact Norm Identities

Algebraic core for Section 2 of *Canonical local signed permutation designs and
deterministic exact multisets* (`paper/signed.tex`):

* `hPoly m j`: complete homogeneous symmetric polynomial `h_j(1, ..., m)`.
* `bCoeff m j`: signed reciprocal coefficient `(-1)^j h_j(1, ..., m)`.
* `alpha n s l`: canonical coefficient `α_{n,s,l} = ∑_{j=0}^{s-l} (-1)^j h_j(1, ..., max(n-s-1, 0))`.
* `prodPoly q`: length generating polynomial `F_q(z) = ∏_{j=0}^{q-1} (1 + j z)`.
* Formal reciprocal identity, sign alternation, strict nonvanishing for `n ≥ s + 3`,
  uniform `n^(2s)` bounds, and the exact total-variation identity
  `∑_{l ≤ s} [z^l] F_n(z) * |α_{n,s,l}| = (n)_s * C(n - 2, s)` for `1 ≤ s ≤ n - 2`.
-/

namespace CanonicalSigned

open scoped BigOperators
open Polynomial Finset

/-- Auxiliary structural recursion for `hPoly`. -/
def hPolyAux (prev : ℕ → ℤ) (c : ℕ) : ℕ → ℤ
  | 0 => 1
  | j + 1 => prev (j + 1) + (c : ℤ) * hPolyAux prev c j

/-- Complete homogeneous symmetric polynomial `h_j(1, ..., m)` defined by the
standard recurrence from `∏_{i=1}^m (1 - i z)^{-1}`. -/
def hPoly : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, j => hPolyAux (hPoly m) (m + 1) j

@[simp] lemma hPoly_zero_zero : hPoly 0 0 = 1 := rfl
@[simp] lemma hPoly_zero_succ (j : ℕ) : hPoly 0 (j + 1) = 0 := rfl
@[simp] lemma hPoly_zero_right (m : ℕ) : hPoly m 0 = 1 := by
  cases m <;> rfl
lemma hPoly_succ_succ (m j : ℕ) :
    hPoly (m + 1) (j + 1) = hPoly m (j + 1) + ((m + 1 : ℕ) : ℤ) * hPoly (m + 1) j := rfl

lemma hPoly_nonneg (m j : ℕ) : 0 ≤ hPoly m j := by
  induction m generalizing j with
  | zero =>
    cases j <;> simp
  | succ m ihm =>
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [hPoly_succ_succ]
      have h1 := ihm (j + 1)
      positivity

lemma hPoly_one_left (j : ℕ) : hPoly 1 j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hPoly_succ_succ, hPoly_zero_succ, ih]
    ring

lemma hPoly_le_succ_right {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    hPoly m j ≤ hPoly m (j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction m generalizing j with
  | zero =>
    simp [hPoly_one_left]
  | succ m ihm =>
    rw [hPoly_succ_succ]
    have h1 : hPoly (m + 1) (j + 1) ≥ 0 := hPoly_nonneg _ _
    have h2 : hPoly (m + 2) j ≥ 0 := hPoly_nonneg _ _
    have hmul : (1 : ℤ) * hPoly (m + 2) j ≤ ((m + 2 : ℕ) : ℤ) * hPoly (m + 2) j := by
      apply mul_le_mul_of_nonneg_right _ h2
      omega
    linarith

lemma hPoly_one_eq_sum (m : ℕ) :
    hPoly m 1 = ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hPoly_succ_succ, ih, hPoly_zero_right, Finset.sum_range_succ]
    ring

lemma hPoly_one_gt_one {m : ℕ} (hm : 2 ≤ m) : 1 < hPoly m 1 := by
  rw [hPoly_one_eq_sum]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range m := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  have hle : ∑ i ∈ ({0, 1} : Finset ℕ), ((i + 1 : ℕ) : ℤ) ≤
      ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hcalc : ∑ i ∈ ({0, 1} : Finset ℕ), ((i + 1 : ℕ) : ℤ) = 3 := by decide
  linarith

lemma hPoly_le_sum_pow (m j : ℕ) :
    hPoly m j ≤ (∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℤ)) ^ j := by
  induction m generalizing j with
  | zero =>
    cases j <;> simp
  | succ m ihm =>
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [hPoly_succ_succ, pow_succ]
      set S : ℤ := ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℤ)
      have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
      have hsum : ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℤ) = S + ((m + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ]
      rw [hsum]
      have h1 : hPoly m (j + 1) ≤ S ^ (j + 1) := ihm (j + 1)
      have h2 : S ^ (j + 1) = S ^ j * S := pow_succ S j
      have h3 : S ^ j ≤ (S + ((m + 1 : ℕ) : ℤ)) ^ j :=
        pow_le_pow_left₀ hS (by linarith [show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity]) j
      have h4 : S ^ j * S ≤ (S + ((m + 1 : ℕ) : ℤ)) ^ j * S :=
        mul_le_mul_of_nonneg_right h3 hS
      have h5 : ((m + 1 : ℕ) : ℤ) * hPoly (m + 1) j ≤
          ((m + 1 : ℕ) : ℤ) * (S + ((m + 1 : ℕ) : ℤ)) ^ j := by
        rw [← hsum]
        exact mul_le_mul_of_nonneg_left ihj (by positivity)
      linarith

/-- Signed reciprocal coefficient `b_j = (-1)^j h_j(1, ..., m)`. -/
def bCoeff (m j : ℕ) : ℤ := (-1) ^ j * hPoly m j

@[simp] lemma bCoeff_zero_zero : bCoeff 0 0 = 1 := by simp [bCoeff]
@[simp] lemma bCoeff_zero_succ (j : ℕ) : bCoeff 0 (j + 1) = 0 := by simp [bCoeff]
@[simp] lemma bCoeff_zero_right (m : ℕ) : bCoeff m 0 = 1 := by simp [bCoeff]

lemma bCoeff_rec (m j : ℕ) :
    bCoeff (m + 1) (j + 1) + ((m + 1 : ℕ) : ℤ) * bCoeff (m + 1) j = bCoeff m (j + 1) := by
  simp only [bCoeff, hPoly_succ_succ, pow_succ]
  ring

/-- Canonical coefficient `α_{n,s,l} = ∑_{j=0}^{s-l} (-1)^j h_j(1, ..., max(n-s-1, 0))`. -/
def alpha (n s l : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (s + 1 - l), bCoeff (n - s - 1) j

lemma alpha_eq_one_of_ge {n s l : ℕ} (hns : n - 1 ≤ s) (hl : l ≤ s) :
    alpha n s l = 1 := by
  have hm : n - s - 1 = 0 := by omega
  unfold alpha
  rw [hm]
  have hpos : s + 1 - l = (s - l) + 1 := by omega
  rw [hpos, Finset.sum_range_succ']
  simp

/-- Alternating partial sums of a nondecreasing sequence starting from `a 0 = 1` have
sign `(-1)^k`. -/
lemma alternating_sum_sign {a : ℕ → ℤ} (h0 : 0 ≤ a 0)
    (hmono : ∀ j, a j ≤ a (j + 1)) (k : ℕ) :
    0 ≤ (-1 : ℤ) ^ k * ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * a j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [h0]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have := hmono 0
      linarith
    | k + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hih := ih k (by omega)
      have hm := hmono (k + 1)
      have hp1 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by rw [pow_add]; ring
      have hp2 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
      have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      have hcalc : (-1 : ℤ) ^ (k + 2) *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * a j +
            (-1 : ℤ) ^ (k + 1) * a (k + 1) + (-1 : ℤ) ^ (k + 2) * a (k + 2)) =
          (-1 : ℤ) ^ k * ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * a j +
          (a (k + 2) - a (k + 1)) := by
        rw [hp1, hp2]
        linear_combination (a (k + 2) - a (k + 1)) * hsq
      linarith

lemma alternating_sum_strict {a : ℕ → ℤ} (h0 : 0 < a 0) (h1 : a 0 < a 1)
    (hmono : ∀ j, a j ≤ a (j + 1)) (k : ℕ) :
    0 < (-1 : ℤ) ^ k * ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * a j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [h0]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      linarith
    | k + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hih := ih k (by omega)
      have hm := hmono (k + 1)
      have hp1 : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by rw [pow_add]; ring
      have hp2 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
      have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      have hcalc : (-1 : ℤ) ^ (k + 2) *
          (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * a j +
            (-1 : ℤ) ^ (k + 1) * a (k + 1) + (-1 : ℤ) ^ (k + 2) * a (k + 2)) =
          (-1 : ℤ) ^ k * ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * a j +
          (a (k + 2) - a (k + 1)) := by
        rw [hp1, hp2]
        linear_combination (a (k + 2) - a (k + 1)) * hsq
      linarith

lemma alpha_sign {n s l : ℕ} (hns : s + 2 ≤ n) (hl : l ≤ s) :
    0 ≤ (-1 : ℤ) ^ (s - l) * alpha n s l := by
  unfold alpha bCoeff
  have hrange : s + 1 - l = (s - l) + 1 := by omega
  rw [hrange]
  exact alternating_sum_sign (by simp) (hPoly_le_succ_right (by omega)) (s - l)

lemma abs_alpha_eq {n s l : ℕ} (hns : s + 2 ≤ n) (hl : l ≤ s) :
    |alpha n s l| = (-1 : ℤ) ^ (s - l) * alpha n s l := by
  have h := alpha_sign hns hl
  rcases Nat.even_or_odd (s - l) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hp : (-1 : ℤ) ^ (s - l) = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
    rw [hp, one_mul] at h ⊢
    exact abs_of_nonneg h
  · have hp : (-1 : ℤ) ^ (s - l) = -1 := by rw [hk, pow_add, pow_mul]; norm_num
    rw [hp] at h ⊢
    have hle : alpha n s l ≤ 0 := by linarith
    rw [abs_of_nonpos hle]
    ring

lemma alpha_ne_zero {n s l : ℕ} (hns : s + 3 ≤ n) (hl : l ≤ s) :
    alpha n s l ≠ 0 := by
  have hstrict : 0 < (-1 : ℤ) ^ (s - l) * alpha n s l := by
    unfold alpha bCoeff
    have hrange : s + 1 - l = (s - l) + 1 := by omega
    rw [hrange]
    exact alternating_sum_strict (by simp)
      (by simpa using hPoly_one_gt_one (m := n - s - 1) (by omega))
      (hPoly_le_succ_right (by omega)) (s - l)
  intro hzero
  rw [hzero, mul_zero] at hstrict
  exact lt_irrefl 0 hstrict

/-- Length-generating polynomial `F_q(z) = ∏_{j=0}^{q-1} (1 + j z)`. -/
noncomputable def prodPoly (q : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range q, (1 + Polynomial.C (j : ℤ) * Polynomial.X)

@[simp] lemma prodPoly_zero : prodPoly 0 = 1 := by simp [prodPoly]
@[simp] lemma prodPoly_one : prodPoly 1 = 1 := by simp [prodPoly]
lemma prodPoly_succ (q : ℕ) :
    prodPoly (q + 1) = prodPoly q * (1 + Polynomial.C (q : ℤ) * Polynomial.X) := by
  simp [prodPoly, Finset.prod_range_succ]

lemma prodPoly_coeff_nonneg (q k : ℕ) : 0 ≤ (prodPoly q).coeff k := by
  induction q generalizing k with
  | zero =>
    simp only [prodPoly_zero, coeff_one]
    split_ifs <;> norm_num
  | succ q ih =>
    rw [prodPoly_succ, mul_add, mul_one, coeff_add]
    have h1 : 0 ≤ (prodPoly q).coeff k := ih k
    have h2 : 0 ≤ (prodPoly q * (Polynomial.C (q : ℤ) * Polynomial.X)).coeff k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [← mul_assoc, coeff_mul_X, coeff_mul_C]
        exact mul_nonneg (ih k) (by positivity)
    linarith

lemma prodPoly_coeff_zero (q : ℕ) : (prodPoly q).coeff 0 = 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [prodPoly_succ, mul_add, mul_one, coeff_add, ih]
    simp

lemma prodPoly_coeff_succ (q k : ℕ) :
    (prodPoly (q + 1)).coeff (k + 1) =
      (prodPoly q).coeff (k + 1) + (q : ℤ) * (prodPoly q).coeff k := by
  rw [prodPoly_succ, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C]
  ring

/-- Exact reciprocal identity: `[z^r] (F_q(z) * ∑_{j ≥ 0} b_j(q-1) z^j) = δ_{r, 0}`. -/
lemma prodPoly_mul_bCoeff (q r : ℕ) :
    ∑ l ∈ Finset.range (r + 1), (prodPoly q).coeff l * bCoeff (q - 1) (r - l) =
      if r = 0 then 1 else 0 := by
  induction q generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.zero_sub, Nat.succ_ne_zero, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro l hl
      cases l with
      | zero => simp
      | succ l => simp [prodPoly_zero, Polynomial.coeff_one]
  | succ q ih =>
    cases q with
    | zero =>
      cases r with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro l hl
        cases l with
        | zero => simp
        | succ l => simp [prodPoly_one, Polynomial.coeff_one]
    | succ q =>
      cases r with
      | zero => simp [prodPoly_coeff_zero]
      | succ r =>
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
        have hstep :
            ∑ l ∈ Finset.range (r + 2),
              (prodPoly (q + 2)).coeff l * bCoeff (q + 1) (r + 1 - l) =
            ∑ l ∈ Finset.range (r + 2),
              (prodPoly (q + 1)).coeff l * bCoeff q (r + 1 - l) := by
          rw [Finset.sum_range_succ' (fun l => (prodPoly (q + 2)).coeff l * bCoeff (q + 1) (r + 1 - l))]
          rw [Finset.sum_range_succ' (fun l => (prodPoly (q + 1)).coeff l * bCoeff q (r + 1 - l))]
          simp only [prodPoly_coeff_zero, one_mul, Nat.sub_zero]
          have hsplit :
              ∑ k ∈ Finset.range (r + 1),
                (prodPoly (q + 2)).coeff (k + 1) * bCoeff (q + 1) (r + 1 - (k + 1)) =
              ∑ k ∈ Finset.range (r + 1),
                (prodPoly (q + 1)).coeff (k + 1) * bCoeff (q + 1) (r - k) +
              ∑ k ∈ Finset.range (r + 1),
                ((q + 1 : ℕ) : ℤ) * (prodPoly (q + 1)).coeff k * bCoeff (q + 1) (r - k) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k _
            rw [prodPoly_coeff_succ (q + 1) k]
            have : r + 1 - (k + 1) = r - k := by omega
            rw [this]; ring
          rw [hsplit]
          -- Reindex the first sum and pair with the second sum via `bCoeff_rec`.
          rw [Finset.sum_range_succ (fun k => (prodPoly (q + 1)).coeff (k + 1) * bCoeff (q + 1) (r - k))]
          rw [Finset.sum_range_succ' (fun k => ((q + 1 : ℕ) : ℤ) * (prodPoly (q + 1)).coeff k * bCoeff (q + 1) (r - k))]
          rw [Finset.sum_range_succ (fun k => (prodPoly (q + 1)).coeff (k + 1) * bCoeff q (r + 1 - (k + 1)))]
          simp only [Nat.sub_self, bCoeff_zero_right, mul_one, prodPoly_coeff_zero, Nat.sub_zero]
          have hpair :
              ∑ k ∈ Finset.range r, (prodPoly (q + 1)).coeff (k + 1) * bCoeff (q + 1) (r - k) +
              ∑ k ∈ Finset.range r, ((q + 1 : ℕ) : ℤ) * (prodPoly (q + 1)).coeff (k + 1) * bCoeff (q + 1) (r - (k + 1)) =
              ∑ k ∈ Finset.range r, (prodPoly (q + 1)).coeff (k + 1) * bCoeff q (r + 1 - (k + 1)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have hrk1 : r - k = (r - (k + 1)) + 1 := by omega
            have hrk2 : r + 1 - (k + 1) = (r - (k + 1)) + 1 := by omega
            rw [hrk1, hrk2]
            have hb := bCoeff_rec q (r - (k + 1))
            linear_combination (prodPoly (q + 1)).coeff (k + 1) * hb
          have hb0 := bCoeff_rec q r
          linarith
        rw [hstep]
        simpa [Nat.add_sub_cancel] using ih (r + 1)

/-- Equation (2.5) of the manuscript:
`∑_{l=0}^c ([z^l] F_q(z)) * (∑_{j=0}^{c-l} b_j(q-1)) = 1`. -/
lemma prodPoly_alpha_sum (q c : ℕ) :
    ∑ l ∈ Finset.range (c + 1),
      (prodPoly q).coeff l * ∑ j ∈ Finset.range (c + 1 - l), bCoeff (q - 1) j = 1 := by
  have hswap :
      ∑ l ∈ Finset.range (c + 1),
        (prodPoly q).coeff l * ∑ j ∈ Finset.range (c + 1 - l), bCoeff (q - 1) j =
      ∑ r ∈ Finset.range (c + 1),
        ∑ l ∈ Finset.range (r + 1), (prodPoly q).coeff l * bCoeff (q - 1) (r - l) := by
    trans ∑ x ∈ (Finset.range (c + 1)).sigma (fun l => Finset.range (c + 1 - l)),
        (prodPoly q).coeff x.1 * bCoeff (q - 1) x.2
    · rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
    · symm
      trans ∑ y ∈ (Finset.range (c + 1)).sigma (fun r => Finset.range (r + 1)),
          (prodPoly q).coeff y.2 * bCoeff (q - 1) (y.1 - y.2)
      · rw [Finset.sum_sigma]
      · refine Finset.sum_bij (fun y _ => ⟨y.2, y.1 - y.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨r, l⟩ hy
          simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
          omega
        · intro ⟨r₁, l₁⟩ hy₁ ⟨r₂, l₂⟩ hy₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hy₁ hy₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨rfl, hsub⟩
          ext
          · dsimp; omega
          · rfl
        · intro ⟨l, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          refine ⟨⟨l + j, l⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simp
        · intro ⟨r, l⟩ _
          rfl
  rw [hswap]
  have hinner :
      ∑ r ∈ Finset.range (c + 1),
        ∑ l ∈ Finset.range (r + 1), (prodPoly q).coeff l * bCoeff (q - 1) (r - l) =
      ∑ r ∈ Finset.range (c + 1), (if r = 0 then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro r _
    exact prodPoly_mul_bCoeff q r
  rw [hinner, Finset.sum_ite_eq']
  simp

/-! ### Uniform `n^(2s)` bounds (Theorem 2.1) -/

lemma prodPoly_coeff_le_sum_pow (n k : ℕ) :
    (prodPoly n).coeff k ≤ (∑ i ∈ Finset.range n, (i : ℤ)) ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [prodPoly_zero, Polynomial.coeff_one]
  | succ n ihn =>
    cases k with
    | zero => simp [prodPoly_coeff_zero]
    | succ k =>
      rw [prodPoly_coeff_succ, pow_succ]
      set S : ℤ := ∑ i ∈ Finset.range n, (i : ℤ)
      have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
      have hsum : ∑ i ∈ Finset.range (n + 1), (i : ℤ) = S + (n : ℤ) := by
        rw [Finset.sum_range_succ]
      rw [hsum]
      have h1 : (prodPoly n).coeff (k + 1) ≤ S ^ (k + 1) := ihn (k + 1)
      have h2 : S ^ (k + 1) = S ^ k * S := pow_succ S k
      have h3 : S ^ k ≤ (S + (n : ℤ)) ^ k :=
        pow_le_pow_left₀ hS (by linarith [show (0 : ℤ) ≤ (n : ℤ) by positivity]) k
      have h4 : S ^ k * S ≤ (S + (n : ℤ)) ^ k * S := mul_le_mul_of_nonneg_right h3 hS
      have h5 : (n : ℤ) * (prodPoly n).coeff k ≤ (n : ℤ) * (S + (n : ℤ)) ^ k := by
        have hk := ihn k
        exact mul_le_mul_of_nonneg_left (le_trans hk h3) (by positivity)
      linarith

lemma sum_geom_le_one_add_pow (X : ℤ) (hX : 0 ≤ X) (s : ℕ) :
    ∑ d ∈ Finset.range (s + 1), X ^ d ≤ (1 + X) ^ s := by
  rw [add_comm (1 : ℤ) X, add_pow]
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_range] at hd
  have hchoose : (1 : ℤ) ≤ ((s.choose d : ℕ) : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hXd : 0 ≤ X ^ d := pow_nonneg hX d
  simpa using mul_le_mul_of_nonneg_left hchoose hXd

lemma one_add_S1_add_S0_le_sq {n s : ℕ} (hn1 : 1 ≤ n) (hs1 : 1 ≤ s) :
    1 + ∑ i ∈ Finset.range n, (i : ℤ) +
      ∑ i ∈ Finset.range (n - s - 1), ((i + 1 : ℕ) : ℤ) ≤ (n : ℤ) ^ 2 := by
  have hsum_range : ∀ k : ℕ, 2 * ∑ i ∈ Finset.range k, (i : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hsum_succ : ∀ k : ℕ,
      2 * ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h1 := hsum_range n
  have h2 := hsum_succ (n - s - 1)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    simp
  · have hm : n - s - 1 ≤ n - 2 := by omega
    have hm_cast : ((n - s - 1 : ℕ) : ℤ) ≤ (n : ℤ) - 2 := by omega
    have hm_nonneg : (0 : ℤ) ≤ ((n - s - 1 : ℕ) : ℤ) := by positivity
    have hprod : ((n - s - 1 : ℕ) : ℤ) * (((n - s - 1 : ℕ) : ℤ) + 1) ≤
        ((n : ℤ) - 2) * ((n : ℤ) - 1) := by
      nlinarith
    nlinarith

lemma sum_prodPoly_coeff_le_pow {n s : ℕ} (hn1 : 1 ≤ n) (hs1 : 1 ≤ s) :
    ∑ k ∈ Finset.range (s + 1), (prodPoly n).coeff k ≤ (n : ℤ) ^ (2 * s) := by
  set S1 : ℤ := ∑ i ∈ Finset.range n, (i : ℤ)
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (n - s - 1), ((i + 1 : ℕ) : ℤ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : ∑ k ∈ Finset.range (s + 1), (prodPoly n).coeff k ≤
      ∑ k ∈ Finset.range (s + 1), S1 ^ k :=
    Finset.sum_le_sum (fun k _ => prodPoly_coeff_le_sum_pow n k)
  have h2 : ∑ k ∈ Finset.range (s + 1), S1 ^ k ≤ (1 + S1) ^ s :=
    sum_geom_le_one_add_pow S1 hS1 s
  have h3 : 1 + S1 ≤ (n : ℤ) ^ 2 := by
    have := one_add_S1_add_S0_le_sq (n := n) (s := s) hn1 hs1
    linarith
  have h4 : (1 + S1) ^ s ≤ ((n : ℤ) ^ 2) ^ s := pow_le_pow_left₀ (by linarith) h3 s
  rw [← pow_mul] at h4
  linarith

lemma sum_prodPoly_coeff_mul_abs_alpha_le_pow {n s : ℕ} (hn1 : 1 ≤ n) (hs1 : 1 ≤ s) :
    ∑ k ∈ Finset.range (s + 1), (prodPoly n).coeff k * |alpha n s k| ≤ (n : ℤ) ^ (2 * s) := by
  set S1 : ℤ := ∑ i ∈ Finset.range n, (i : ℤ)
  set S0 : ℤ := ∑ i ∈ Finset.range (n - s - 1), ((i + 1 : ℕ) : ℤ)
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : ∑ k ∈ Finset.range (s + 1), (prodPoly n).coeff k * |alpha n s k| ≤
      ∑ k ∈ Finset.range (s + 1),
        ∑ j ∈ Finset.range (s + 1 - k), S1 ^ k * S0 ^ j := by
    apply Finset.sum_le_sum
    intro k _
    have habs : |alpha n s k| ≤ ∑ j ∈ Finset.range (s + 1 - k), hPoly (n - s - 1) j := by
      unfold alpha
      calc |∑ j ∈ Finset.range (s + 1 - k), bCoeff (n - s - 1) j|
          ≤ ∑ j ∈ Finset.range (s + 1 - k), |bCoeff (n - s - 1) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (s + 1 - k), hPoly (n - s - 1) j := by
            apply Finset.sum_congr rfl
            intro j _
            simp [bCoeff, abs_mul, abs_of_nonneg (hPoly_nonneg _ _)]
    have hcoeff_nonneg : 0 ≤ (prodPoly n).coeff k := prodPoly_coeff_nonneg n k
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (s + 1 - k), hPoly (n - s - 1) j :=
      Finset.sum_nonneg (fun j _ => hPoly_nonneg _ _)
    calc (prodPoly n).coeff k * |alpha n s k|
        ≤ (prodPoly n).coeff k * ∑ j ∈ Finset.range (s + 1 - k), hPoly (n - s - 1) j :=
          mul_le_mul_of_nonneg_left habs hcoeff_nonneg
      _ ≤ S1 ^ k * ∑ j ∈ Finset.range (s + 1 - k), hPoly (n - s - 1) j :=
          mul_le_mul_of_nonneg_right (prodPoly_coeff_le_sum_pow n k) hsum_nonneg
      _ = ∑ j ∈ Finset.range (s + 1 - k), S1 ^ k * hPoly (n - s - 1) j :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range (s + 1 - k), S1 ^ k * S0 ^ j :=
          Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hPoly_le_sum_pow (n - s - 1) j) (pow_nonneg hS1 k))
  -- Group by total degree `d = k + j`.
  have h2 : ∑ k ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - k), S1 ^ k * S0 ^ j =
      ∑ d ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (d + 1), S1 ^ k * S0 ^ (d - k) := by
    trans ∑ x ∈ (Finset.range (s + 1)).sigma (fun k => Finset.range (s + 1 - k)),
        S1 ^ x.1 * S0 ^ x.2
    · rw [Finset.sum_sigma]
    · symm
      trans ∑ y ∈ (Finset.range (s + 1)).sigma (fun d => Finset.range (d + 1)),
          S1 ^ y.2 * S0 ^ (y.1 - y.2)
      · rw [Finset.sum_sigma]
      · refine Finset.sum_bij (fun y _ => ⟨y.2, y.1 - y.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨d, k⟩ hy
          simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega
        · intro ⟨d₁, k₁⟩ hy₁ ⟨d₂, k₂⟩ hy₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hy₁ hy₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨rfl, hsub⟩
          ext
          · dsimp; omega
          · rfl
        · intro ⟨k, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          exact ⟨⟨k + j, k⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩
        · intro _ _; rfl
  have h3 : ∑ d ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (d + 1), S1 ^ k * S0 ^ (d - k) ≤
      ∑ d ∈ Finset.range (s + 1), (S1 + S0) ^ d := by
    apply Finset.sum_le_sum
    intro d _
    rw [add_pow]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    have hc : (1 : ℤ) ≤ ((d.choose k : ℕ) : ℤ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hprod : 0 ≤ S1 ^ k * S0 ^ (d - k) := mul_nonneg (pow_nonneg hS1 k) (pow_nonneg hS0 _)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hc hprod
  have h4 : ∑ d ∈ Finset.range (s + 1), (S1 + S0) ^ d ≤ (1 + (S1 + S0)) ^ s :=
    sum_geom_le_one_add_pow (S1 + S0) (by linarith) s
  have h5 : 1 + (S1 + S0) ≤ (n : ℤ) ^ 2 := by
    have := one_add_S1_add_S0_le_sq (n := n) (s := s) hn1 hs1
    linarith
  have h6 : (1 + (S1 + S0)) ^ s ≤ ((n : ℤ) ^ 2) ^ s := pow_le_pow_left₀ (by linarith) h5 s
  rw [← pow_mul] at h6
  linarith

/-! ### Exact total variation closed form (Theorem 2.3) -/

/-- The numerator polynomial `∏_{j=2}^{n-1} (1 + j z)` after canceling `1 - z` and sending `z ↦ -z`. -/
noncomputable def prodPolyFrom2 (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Ico 2 n, (1 + Polynomial.C (j : ℤ) * Polynomial.X)

lemma prodPolyFrom2_le_two {n : ℕ} (hn : n ≤ 2) : prodPolyFrom2 n = 1 := by
  unfold prodPolyFrom2
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]

lemma prodPolyFrom2_succ {n : ℕ} (hn : 2 ≤ n) :
    prodPolyFrom2 (n + 1) = prodPolyFrom2 n * (1 + Polynomial.C (n : ℤ) * Polynomial.X) := by
  unfold prodPolyFrom2
  rw [Finset.prod_Ico_succ_top hn]

lemma prodPolyFrom2_coeff_zero (n : ℕ) : (prodPolyFrom2 n).coeff 0 = 1 := by
  induction n with
  | zero => simp [prodPolyFrom2_le_two]
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [prodPolyFrom2_le_two (n := n + 1) (by omega)]; simp
    · rw [prodPolyFrom2_succ hn, mul_add, mul_one, coeff_add, ih]; simp

lemma prodPolyFrom2_coeff_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (prodPolyFrom2 (n + 1)).coeff (k + 1) =
      (prodPolyFrom2 n).coeff (k + 1) + (n : ℤ) * (prodPolyFrom2 n).coeff k := by
  rw [prodPolyFrom2_succ hn, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C]
  ring

/-- Polynomial relation `F_n(z) = (1 + z) * ∏_{j=2}^{n-1} (1 + j z)` for `n ≥ 2`. -/
lemma prodPoly_eq_one_add_X_mul_from2 {n : ℕ} (hn : 2 ≤ n) :
    prodPoly n = (1 + Polynomial.X) * prodPolyFrom2 n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [prodPoly, prodPolyFrom2_le_two, Finset.prod_range_succ]
  | succ n hn ih =>
    rw [prodPoly_succ, prodPolyFrom2_succ hn, ih, mul_assoc]

lemma prodPoly_coeff_eq_from2 {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (prodPoly n).coeff k =
      (prodPolyFrom2 n).coeff k + (if k = 0 then 0 else (prodPolyFrom2 n).coeff (k - 1)) := by
  rw [prodPoly_eq_one_add_X_mul_from2 hn, add_mul, one_mul, coeff_add]
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul]

/-- The `[z^s]` coefficient of `∏_{j=2}^{n-1} (1 + j z) / ∏_{j=1}^m (1 - j z)`. -/
noncomputable def tvSeriesCoeff (n m s : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (s + 1), (prodPolyFrom2 n).coeff k * hPoly m (s - k)

lemma tvSeriesCoeff_zero_right (n m : ℕ) : tvSeriesCoeff n m 0 = 1 := by
  simp [tvSeriesCoeff, prodPolyFrom2_coeff_zero]

/-- At `m = 1`, `h_j(1) = 1`, so `tvSeriesCoeff n 1 (n - 2) = ∑_{k=0}^{n-2} [z^k] ∏_{j=2}^{n-1} (1 + j z) = (n)_{n-2}`. -/
lemma prodPolyFrom2_natDegree_le (n : ℕ) : (prodPolyFrom2 n).natDegree ≤ n - 2 := by
  induction n with
  | zero => simp [prodPolyFrom2_le_two]
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [prodPolyFrom2_le_two (n := n + 1) (by omega)]; simp
    · rw [prodPolyFrom2_succ hn]
      have hdeg1 : (1 + Polynomial.C (n : ℤ) * Polynomial.X).natDegree ≤ 1 := by
        calc (1 + Polynomial.C (n : ℤ) * Polynomial.X).natDegree
            ≤ max (1 : Polynomial ℤ).natDegree (Polynomial.C (n : ℤ) * Polynomial.X).natDegree :=
              natDegree_add_le _ _
          _ ≤ max 0 (0 + 1) := by
              gcongr
              · simp
              · exact le_trans (natDegree_mul_le) (by simp)
          _ = 1 := by simp
      have := le_trans (natDegree_mul_le) (Nat.add_le_add ih hdeg1)
      omega

lemma prodPolyFrom2_eval_one {n : ℕ} (hn : 2 ≤ n) :
    (prodPolyFrom2 n).eval 1 = (n.descFactorial (n - 2) : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [prodPolyFrom2_le_two]
  | succ n hn ih =>
    rw [prodPolyFrom2_succ hn, eval_mul, ih]
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one]
    have hdesc : (n + 1).descFactorial (n + 1 - 2) = (n + 1) * n.descFactorial (n - 2) := by
      have h1 : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ]
    rw [hdesc]
    push_cast
    ring

lemma tvSeriesCoeff_top {n : ℕ} (hn : 2 ≤ n) :
    tvSeriesCoeff n 1 (n - 2) = (n.descFactorial (n - 2) : ℤ) := by
  unfold tvSeriesCoeff
  have h1 : ∑ k ∈ Finset.range (n - 2 + 1), (prodPolyFrom2 n).coeff k * hPoly 1 (n - 2 - k) =
      ∑ k ∈ Finset.range (n - 2 + 1), (prodPolyFrom2 n).coeff k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hPoly_one_left, mul_one]
  rw [h1, ← prodPolyFrom2_eval_one hn]
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (prodPolyFrom2_natDegree_le n) (Nat.lt_succ_self _))]
  simp

/-- The key Pascal-type recurrence:
`tvSeriesCoeff (n + 1) (m + 1) (s + 1) = tvSeriesCoeff n m (s + 1) + (n + m + 1) * tvSeriesCoeff n (m + 1) s`. -/
lemma tvSeriesCoeff_rec {n m s : ℕ} (hn : 2 ≤ n) :
    tvSeriesCoeff (n + 1) (m + 1) (s + 1) =
      tvSeriesCoeff n m (s + 1) + ((n + m + 1 : ℕ) : ℤ) * tvSeriesCoeff n (m + 1) s := by
  unfold tvSeriesCoeff
  rw [Finset.sum_range_succ' (fun k => (prodPolyFrom2 (n + 1)).coeff k * hPoly (m + 1) (s + 1 - k))]
  rw [Finset.sum_range_succ' (fun k => (prodPolyFrom2 n).coeff k * hPoly m (s + 1 - k))]
  simp only [prodPolyFrom2_coeff_zero, one_mul, Nat.sub_zero, prodPolyFrom2_coeff_succ hn]
  have hsplit :
      ∑ k ∈ Finset.range (s + 1),
        ((prodPolyFrom2 n).coeff (k + 1) + (n : ℤ) * (prodPolyFrom2 n).coeff k) *
          hPoly (m + 1) (s + 1 - (k + 1)) =
      ∑ k ∈ Finset.range (s + 1),
        (prodPolyFrom2 n).coeff (k + 1) * hPoly (m + 1) (s - k) +
      (n : ℤ) * ∑ k ∈ Finset.range (s + 1),
        (prodPolyFrom2 n).coeff k * hPoly (m + 1) (s - k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have : s + 1 - (k + 1) = s - k := by omega
    rw [this]; ring
  rw [hsplit]
  -- Expand `hPoly (m + 1) (s - k)` for `k < s` using `hPoly_succ_succ`.
  rw [Finset.sum_range_succ (fun k => (prodPolyFrom2 n).coeff (k + 1) * hPoly (m + 1) (s - k))]
  rw [Finset.sum_range_succ (fun k => (prodPolyFrom2 n).coeff (k + 1) * hPoly m (s + 1 - (k + 1)))]
  rw [Finset.sum_range_succ' (fun k => (prodPolyFrom2 n).coeff k * hPoly (m + 1) (s - k))]
  simp only [Nat.sub_self, hPoly_zero_right, mul_one, prodPolyFrom2_coeff_zero, Nat.sub_zero]
  have hmid :
      ∑ k ∈ Finset.range s, (prodPolyFrom2 n).coeff (k + 1) * hPoly (m + 1) (s - k) =
      ∑ k ∈ Finset.range s, (prodPolyFrom2 n).coeff (k + 1) * hPoly m (s + 1 - (k + 1)) +
      ((m + 1 : ℕ) : ℤ) * ∑ k ∈ Finset.range s,
        (prodPolyFrom2 n).coeff (k + 1) * hPoly (m + 1) (s - (k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : s - k = (s - (k + 1)) + 1 := by omega
    have h2 : s + 1 - (k + 1) = (s - (k + 1)) + 1 := by omega
    rw [h1, h2, hPoly_succ_succ]
    ring
  rw [hmid, hPoly_succ_succ m s]
  push_cast
  ring

/-- Closed form: `tvSeriesCoeff n (n - s - 1) s = (n)_s * C(n - 2, s)` for all `s + 2 ≤ n`. -/
lemma tvSeriesCoeff_closed_form : ∀ (n s : ℕ), s + 2 ≤ n →
    tvSeriesCoeff n (n - s - 1) s = (n.descFactorial s : ℤ) * ((n - 2).choose s : ℤ)
  | 0, _, h => by omega
  | 1, _, h => by omega
  | n + 2, 0, _ => by
    simp [tvSeriesCoeff_zero_right]
  | n + 2, s + 1, h => by
    rcases Nat.eq_or_lt_of_le (show s + 1 ≤ n by omega) with hEq | hLt
    · subst hEq
      have hsub : s + 1 + 2 - (s + 1) - 1 = 1 := by omega
      have hsub2 : s + 1 + 2 - 2 = s + 1 := by omega
      rw [hsub, hsub2, Nat.choose_self]
      simpa [hsub2] using tvSeriesCoeff_top (n := s + 1 + 2) (by omega)
    · have hm : n + 2 - (s + 1) - 1 = (n - s - 1) + 1 := by omega
      rw [hm, tvSeriesCoeff_rec (n := n + 1) (m := n - s - 1) (s := s) (by omega)]
      have ih1 := tvSeriesCoeff_closed_form (n + 1) (s + 1) (by omega)
      have ih2 := tvSeriesCoeff_closed_form (n + 1) s (by omega)
      have hm1 : n + 1 - (s + 1) - 1 = n - s - 1 := by omega
      have hm2 : n + 1 - s - 1 = (n - s - 1) + 1 := by omega
      rw [hm1] at ih1
      rw [hm2] at ih2
      rw [ih1, ih2]
      -- Standard identity: `(s + 1) * C(n - 1, s + 1) = (n - 1 - s) * C(n - 1, s)`
      have hch1 : (s + 1) * (n - 1).choose (s + 1) = (n - 1 - s) * (n - 1).choose s := by
        have := Nat.choose_succ_right_eq (n - 1) s
        linarith
      -- And `(s + 1) * C(n, s + 1) = n * C(n - 1, s)`
      have hch2 : (s + 1) * n.choose (s + 1) = n * (n - 1).choose s := by
        have hpascal : n.choose (s + 1) = (n - 1).choose s + (n - 1).choose (s + 1) := by
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn1]
          rw [Nat.choose_succ_succ]
        have hadd : (s + 1) + (n - 1 - s) = n := by omega
        calc (s + 1) * n.choose (s + 1)
            = (s + 1) * (n - 1).choose s + (s + 1) * (n - 1).choose (s + 1) := by
              rw [hpascal, mul_add]
          _ = (s + 1) * (n - 1).choose s + (n - 1 - s) * (n - 1).choose s := by rw [hch1]
          _ = ((s + 1) + (n - 1 - s)) * (n - 1).choose s := by ring
          _ = n * (n - 1).choose s := by rw [hadd]
      -- Falling factorials:
      -- `(n + 2)_{s + 1} = (n + 2) * (n + 1)_s`
      have hd1 : (n + 2).descFactorial (s + 1) = (n + 2) * (n + 1).descFactorial s := by
        simpa using Nat.succ_descFactorial_succ (n + 1) s
      -- `(n + 1)_{s + 1} = (n + 1 - s) * (n + 1)_s`
      have hd2 : (n + 1).descFactorial (s + 1) = (n + 1 - s) * (n + 1).descFactorial s := by
        simp [Nat.descFactorial_succ]
      have hsubn : n + 2 - 2 = n := by omega
      have hsubn1 : n + 1 - 2 = n - 1 := by omega
      rw [hsubn, hsubn1]
      have hcoef : n + 1 + (n - s - 1) + 1 = 2 * n - s + 1 := by omega
      rw [hcoef]
      -- Multiply by `(s + 1 : ℤ) ≠ 0` to clear all binomial factors!
      have hspos : ((s + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hspos
      have hch1z : ((s + 1 : ℕ) : ℤ) * ((n - 1).choose (s + 1) : ℤ) =
          ((n - 1 - s : ℕ) : ℤ) * ((n - 1).choose s : ℤ) := by exact_mod_cast hch1
      have hch2z : ((s + 1 : ℕ) : ℤ) * (n.choose (s + 1) : ℤ) =
          (n : ℤ) * ((n - 1).choose s : ℤ) := by exact_mod_cast hch2
      have hd1z : ((n + 2).descFactorial (s + 1) : ℤ) =
          ((n + 2 : ℕ) : ℤ) * ((n + 1).descFactorial s : ℤ) := by exact_mod_cast hd1
      have hd2z : ((n + 1).descFactorial (s + 1) : ℤ) =
          ((n + 1 - s : ℕ) : ℤ) * ((n + 1).descFactorial s : ℤ) := by exact_mod_cast hd2
      have hz1 : ((n + 1 - s : ℕ) : ℤ) = (n : ℤ) + 1 - (s : ℤ) := by omega
      have hz2 : ((n - 1 - s : ℕ) : ℤ) = (n : ℤ) - 1 - (s : ℤ) := by omega
      have hz3 : ((2 * n - s + 1 : ℕ) : ℤ) = 2 * (n : ℤ) - (s : ℤ) + 1 := by omega
      rw [hz3, hd1z, hd2z, hz1]
      rw [hz2] at hch1z
      calc ((s + 1 : ℕ) : ℤ) *
            (((n : ℤ) + 1 - (s : ℤ)) * ((n + 1).descFactorial s : ℤ) * ((n - 1).choose (s + 1) : ℤ) +
              (2 * (n : ℤ) - (s : ℤ) + 1) * (((n + 1).descFactorial s : ℤ) * ((n - 1).choose s : ℤ)))
          = ((n : ℤ) + 1 - (s : ℤ)) * ((n + 1).descFactorial s : ℤ) *
              (((s + 1 : ℕ) : ℤ) * ((n - 1).choose (s + 1) : ℤ)) +
            ((s + 1 : ℕ) : ℤ) * (2 * (n : ℤ) - (s : ℤ) + 1) *
              ((n + 1).descFactorial s : ℤ) * ((n - 1).choose s : ℤ) := by ring
        _ = ((n : ℤ) + 1 - (s : ℤ)) * ((n + 1).descFactorial s : ℤ) *
              (((n : ℤ) - 1 - (s : ℤ)) * ((n - 1).choose s : ℤ)) +
            ((s + 1 : ℕ) : ℤ) * (2 * (n : ℤ) - (s : ℤ) + 1) *
              ((n + 1).descFactorial s : ℤ) * ((n - 1).choose s : ℤ) := by rw [hch1z]
        _ = ((n + 2 : ℕ) : ℤ) * ((n + 1).descFactorial s : ℤ) *
              ((n : ℤ) * ((n - 1).choose s : ℤ)) := by push_cast; ring
        _ = ((n + 2 : ℕ) : ℤ) * ((n + 1).descFactorial s : ℤ) *
              (((s + 1 : ℕ) : ℤ) * (n.choose (s + 1) : ℤ)) := by rw [← hch2z]
        _ = ((s + 1 : ℕ) : ℤ) *
              (((n + 2 : ℕ) : ℤ) * ((n + 1).descFactorial s : ℤ) * (n.choose (s + 1) : ℤ)) := by ring

/-- Connecting `∑_{l ≤ s} ([z^l] F_n(z)) * |α_{n,s,l}|` to `tvSeriesCoeff n (n - s - 1) s`
via telescoping of `(1 - z)` cancellation! -/
lemma sum_prodPoly_mul_abs_alpha_eq_tvSeriesCoeff {n s : ℕ} (hns : s + 2 ≤ n) :
    ∑ l ∈ Finset.range (s + 1), (prodPoly n).coeff l * |alpha n s l| =
      tvSeriesCoeff n (n - s - 1) s := by
  have hn2 : 2 ≤ n := by omega
  -- Step 1: Replace `|alpha n s l|` by `(-1)^(s-l) * alpha n s l`.
  have h1 :
      ∑ l ∈ Finset.range (s + 1), (prodPoly n).coeff l * |alpha n s l| =
      ∑ l ∈ Finset.range (s + 1),
        (prodPoly n).coeff l * ((-1 : ℤ) ^ (s - l) * alpha n s l) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    rw [abs_alpha_eq hns (by omega)]
  rw [h1]
  -- Step 2: Expand `alpha n s l` and note `(-1)^(s-l) * (-1)^j = (-1)^(s - l - j)`?
  -- Better: group by `q = l + j`!
  -- `(-1)^(s - l) * (-1)^j = (-1)^(s - (l - j))` -- wait:
  -- `(-1)^(s - l) * (-1)^j = (-1)^(s + j - l) = (-1)^(s - (l + j))` since `l + j ≡ l - j (mod 2)`!
  -- Specifically: for `l + j ≤ s`, `(-1)^(s - l) * (-1)^j = (-1)^(s - (l + j))`!
  have hsign : ∀ l j : ℕ, l + j ≤ s →
      (-1 : ℤ) ^ (s - l) * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (s - (l + j)) := by
    intro l j hlj
    have hsplit : s - l = (s - (l + j)) + j := by omega
    rw [hsplit, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  -- Rewrite LHS as `∑_{r=0}^s (-1)^(s - r) * ∑_{l=0}^r ([z^l] F_n(z)) * h_m(r - l)`?
  -- Wait: check sign!
  -- `(-1)^(s - l) * bCoeff m j = (-1)^(s - l) * (-1)^j * hPoly m j = (-1)^(s - (l + j)) * hPoly m j`!
  -- YES!! And when we expand `prodPoly n = (1 + X) * prodPolyFrom2 n`:
  -- `∑_{l=0}^r ([z^l] F_n(z)) * h_m(r - l)`
  -- Wait: if we do `(-1)^l * ([z^l] F_n(z))` FIRST:
  -- `[z^l] F_n(-z) = (-1)^l ([z^l] F_n(z))`
  -- `F_n(-z) = (1 - z) * ∏_{j=2}^{n-1} (1 - j z)`!
  -- So `(-1)^l * [z^l] F_n(z) = (-1)^l * [z^l] from2(z) - (-1)^(l-1) * [z^(l-1)] from2(z)`!
  -- TELESCOPING SUM OVER `r`!!
  have h2 :
      ∑ l ∈ Finset.range (s + 1),
        (prodPoly n).coeff l * ((-1 : ℤ) ^ (s - l) * alpha n s l) =
      ∑ k ∈ Finset.range (s + 1),
        ∑ r ∈ Finset.Ico k (s + 1),
          (-1 : ℤ) ^ (s - r) * (prodPoly n).coeff (r - k) * hPoly (n - s - 1) k := by
    -- Expand `alpha` and reindex by `(k = j, r = l + j)`!
    trans ∑ x ∈ (Finset.range (s + 1)).sigma (fun l => Finset.range (s + 1 - l)),
        (-1 : ℤ) ^ (s - (x.1 + x.2)) * (prodPoly n).coeff x.1 * hPoly (n - s - 1) x.2
    · rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      unfold alpha bCoeff
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hsgn := hsign l j (by omega)
      calc (prodPoly n).coeff l * ((-1 : ℤ) ^ (s - l) * ((-1 : ℤ) ^ j * hPoly (n - s - 1) j))
          = ((-1 : ℤ) ^ (s - l) * (-1 : ℤ) ^ j) * (prodPoly n).coeff l * hPoly (n - s - 1) j := by ring
        _ = (-1 : ℤ) ^ (s - (l + j)) * (prodPoly n).coeff l * hPoly (n - s - 1) j := by rw [hsgn]
    · symm
      trans ∑ y ∈ (Finset.range (s + 1)).sigma (fun k => Finset.Ico k (s + 1)),
          (-1 : ℤ) ^ (s - y.2) * (prodPoly n).coeff (y.2 - y.1) * hPoly (n - s - 1) y.1
      · rw [Finset.sum_sigma]
      · refine Finset.sum_bij (fun y _ => ⟨y.2 - y.1, y.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨k, r⟩ hy
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢; omega
        · intro ⟨k₁, r₁⟩ hy₁ ⟨k₂, r₂⟩ hy₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy₁ hy₂
          have hk : k₁ = k₂ := by
            have := congrArg Sigma.snd heq
            simpa using this
          subst hk
          have hsub : r₁ - k₁ = r₂ - k₁ := congrArg Sigma.fst heq
          have hr : r₁ = r₂ := by omega
          subst hr
          rfl
        · intro ⟨l, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          refine ⟨⟨j, l + j⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega
          · simp
        · intro ⟨k, r⟩ hy
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy
          have : r - k + k = r := Nat.sub_add_cancel hy.2.1
          rw [this]
  rw [h2]
  -- Now evaluate the inner sum over `r ∈ Ico k (s + 1)` by telescoping!
  have htelescope : ∀ t : ℕ,
      ∑ d ∈ Finset.range (t + 1), (-1 : ℤ) ^ (t - d) * (prodPoly n).coeff d =
        (prodPolyFrom2 n).coeff t := by
    intro t
    induction t with
    | zero =>
      simp [prodPoly_coeff_zero, prodPolyFrom2_coeff_zero]
    | succ t ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      have hshift :
          ∑ d ∈ Finset.range (t + 1), (-1 : ℤ) ^ (t + 1 - d) * (prodPoly n).coeff d =
          -(∑ d ∈ Finset.range (t + 1), (-1 : ℤ) ^ (t - d) * (prodPoly n).coeff d) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mem_range] at hd
        have : t + 1 - d = (t - d) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hshift, ih, prodPoly_coeff_eq_from2 hn2 (t + 1)]
      simp
  unfold tvSeriesCoeff
  -- Reindex `k ↦ s - k` in `tvSeriesCoeff`!
  trans ∑ k ∈ Finset.range (s + 1), (prodPolyFrom2 n).coeff (s - k) * hPoly (n - s - 1) k
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_mul]
    congr 1
    rw [← htelescope (s - k)]
    refine Finset.sum_bij (fun r _ => r - k) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      simp only [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro d hd
      simp only [Finset.mem_range] at hd
      exact ⟨d + k, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      have : s - r = s - k - (r - k) := by omega
      rw [this]
  · refine Finset.sum_bij (fun k _ => s - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨s - k, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro k hk; simp only [Finset.mem_range] at hk
      have : s - (s - k) = k := by omega
      rw [this]

/-- Complete algebraic Theorem 2.3 identity:
`∑_{l=0}^s ([z^l] F_n(z)) * |α_{n,s,l}| = (n)_s * C(n - 2, s)` for `s + 2 ≤ n`. -/
theorem sum_prodPoly_mul_abs_alpha_eq {n s : ℕ} (hns : s + 2 ≤ n) :
    ∑ l ∈ Finset.range (s + 1), (prodPoly n).coeff l * |alpha n s l| =
      (n.descFactorial s : ℤ) * ((n - 2).choose s : ℤ) := by
  rw [sum_prodPoly_mul_abs_alpha_eq_tvSeriesCoeff hns, tvSeriesCoeff_closed_form n s hns]

end CanonicalSigned
