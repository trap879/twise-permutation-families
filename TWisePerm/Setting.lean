import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Abstract setting: an orthonormal coordinate system for a function space

`X` is a finite set with the uniform law. `KData X` records an orthonormal family
`e : Fin r → X → ℝ` (orthonormal for the uniform average) whose span `W` contains the constant
function `1`, and whose reproducing kernel `K x y = ∑ i, e i x * e i y` has constant diagonal `r`.

This is the "whitened" form of Section 3 of the paper: `e i x` are the coordinates of the
whitened feature vector `x(g)`, `xbar i` the coordinates of its mean.
-/

namespace TWisePerm

open Finset

/-- Uniform average of a real function on a finite type. -/
noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

/-- Orthonormal coordinates of a function space containing the constants, with reproducing
kernel of constant diagonal `r`. -/
structure KData (X : Type*) [Fintype X] where
  r : ℕ
  e : Fin r → X → ℝ
  ortho : ∀ i j, avg (fun x => e i x * e j x) = if i = j then 1 else 0
  diag : ∀ x, ∑ i, e i x ^ 2 = r
  one_mem : ∃ c : Fin r → ℝ, ∀ x, ∑ i, c i * e i x = 1

namespace KData

variable {X : Type*} [Fintype X] (D : KData X)

/-- The reproducing kernel `K x y = ⟨x(x), x(y)⟩`. -/
noncomputable def K (x y : X) : ℝ := ∑ i, D.e i x * D.e i y

/-- Coordinates of the mean feature vector `x̄`. -/
noncomputable def xbar (i : Fin D.r) : ℝ := avg (D.e i)

/-- Weights `q` on an indexed list of points `p` integrate `W` exactly. -/
def Exact {ι : Type*} [Fintype ι] (p : ι → X) (q : ι → ℝ) : Prop :=
  ∀ i, ∑ k, q k * D.e i (p k) = D.xbar i

lemma K_symm (x y : X) : D.K x y = D.K y x := by
  simp only [K, mul_comm]

lemma K_self (x : X) : D.K x x = D.r := by
  rw [← D.diag x]; simp only [K, sq]

lemma avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

lemma avg_mul_left (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    avg (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, avg (f k) := by
  simp only [avg, Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_div]

lemma avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  have hpos : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos).ne'
  simp [avg, Finset.sum_const, Finset.card_univ, hpos]

/-- Coordinates in the orthonormal family of an element of `W`: if `f = ∑ c i • e i` then
`avg (e j * f) = c j`. -/
lemma avg_e_mul_comb (c : Fin D.r → ℝ) (j : Fin D.r) :
    avg (fun x => D.e j x * ∑ i, c i * D.e i x) = c j := by
  have : (fun x => D.e j x * ∑ i, c i * D.e i x) =
      fun x => ∑ i, c i * (D.e j x * D.e i x) := by
    funext x; rw [Finset.mul_sum]; congr 1; funext i; ring
  rw [this, avg_sum]
  simp only [avg_mul_left, D.ortho]
  simp

/-- The reproducing property on the basis: `avg_y K(x,y) e_j(y) = e_j(x)`. -/
lemma reproduce (x : X) (j : Fin D.r) : avg (fun y => D.K x y * D.e j y) = D.e j x := by
  have : (fun y => D.K x y * D.e j y) = fun y => D.e j y * ∑ i, D.e i x * D.e i y := by
    funext y; simp only [K]; ring
  rw [this, avg_e_mul_comb]

/-- The constant function `1` has coordinates `xbar`. -/
lemma one_eq_comb_xbar (x : X) : ∑ i, D.xbar i * D.e i x = 1 := by
  obtain ⟨c, hc⟩ := D.one_mem
  have hcx : ∀ j, D.xbar j = c j := by
    intro j
    have h1 := D.avg_e_mul_comb c j
    have h2 : (fun y => D.e j y * ∑ i, c i * D.e i y) = D.e j := by
      funext y; rw [hc y, mul_one]
    rw [h2] at h1
    exact h1
  simpa [hcx] using hc x

/-- `⟨x(g), x̄⟩ = 1`. -/
lemma dot_xbar (x : X) : ∑ i, D.e i x * D.xbar i = 1 := by
  rw [← D.one_eq_comb_xbar x]; simp only [mul_comm]

/-- `‖x̄‖² = 1`. -/
lemma xbar_sq_sum [Nonempty X] : ∑ i, D.xbar i ^ 2 = 1 := by
  have h : ∀ i, D.xbar i ^ 2 = D.xbar i * avg (D.e i) := fun i => by rw [sq]; rfl
  simp_rw [h, ← avg_mul_left]
  rw [← avg_sum]
  have : (fun x => ∑ i, D.xbar i * D.e i x) = fun _ => (1 : ℝ) := by
    funext x; exact D.one_eq_comb_xbar x
  rw [this, avg_const]

lemma r_pos [Nonempty X] : 0 < D.r := by
  rcases Nat.eq_zero_or_pos D.r with h | h
  · obtain ⟨x⟩ := ‹Nonempty X›
    have := D.one_eq_comb_xbar x
    have hempty : (Finset.univ : Finset (Fin D.r)) = ∅ := by
      rw [Finset.univ_eq_empty_iff]; rw [h]; exact Fin.isEmpty'
    rw [hempty, Finset.sum_empty] at this
    exact absurd this (by norm_num)
  · exact h

/-- Exact weights have total mass one. -/
lemma Exact.sum_eq_one [Nonempty X] {ι : Type*} [Fintype ι] {p : ι → X} {q : ι → ℝ}
    (h : D.Exact p q) : ∑ k, q k = 1 := by
  have : ∀ k, q k = q k * ∑ i, D.xbar i * D.e i (p k) := fun k => by
    rw [D.one_eq_comb_xbar, mul_one]
  rw [Finset.sum_congr rfl (fun k _ => this k)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ i, ∑ k, q k * (D.xbar i * D.e i (p k)) = D.xbar i ^ 2 := by
    intro i
    rw [sq, ← h i, Finset.mul_sum]
    congr 1; funext k; ring
  simp_rw [h2]
  exact D.xbar_sq_sum

end KData

end TWisePerm
