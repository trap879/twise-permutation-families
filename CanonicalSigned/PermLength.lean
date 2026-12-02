import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Relation
import CanonicalSigned.Homogeneous

/-!
# Permutation Transposition Length, Single-Edge Contraction, and Partial-Map Extensions

Core combinatorial engine for Section 2 of `paper/signed.tex`:

* `cycleCount π`: number of cycles (orbits of `SameCycle π`), including fixed points.
* `transpLen π`: `Fintype.card α - cycleCount π`, the reflection / transposition length `ℓ(π)`.
* Single-edge contraction bijections:
  - Fixed-point removal (`π u = u`): preserves `transpLen`.
  - Edge contraction (`π u = v`, `u ≠ v`): `σ = swap u v * π` fixes `u` and
    `transpLen π = transpLen (σ|_{α \ {u}}) + 1`.
* Length generating polynomial `∑ π : Perm α, X^(transpLen π) = prodPoly (Fintype.card α)`.
* Partial-map completion generating polynomial: for any `a, b : Fin s ↪ α`,
  `∃ c ≤ s, ∑ π ∈ extPerm a b, X^(transpLen π) = X^(s - c) * prodPoly (Fintype.card α - s)`.
* Acyclic partial maps (`NoClosedCycle a b`): every `π ∈ extPerm a b` satisfies
  `s ≤ transpLen π`, and at most one `π ∈ extPerm a b` attains `transpLen π = s`.
-/

namespace CanonicalSigned

open scoped BigOperators
open Equiv Equiv.Perm Finset Polynomial

/-- Helper: coefficient of a finite sum of polynomials. -/
lemma coeff_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Helper: cardinality of `{x : α // x ≠ u}` is `Fintype.card α - 1`. -/
lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    Fintype.card {x : α // x ≠ u} = Fintype.card α - 1 := by
  have h1 : Fintype.card {x : α // ¬ x = u} = Fintype.card α - Fintype.card {x : α // x = u} :=
    Fintype.card_subtype_compl (fun x : α => x = u)
  have h2 : Fintype.card {x : α // x = u} = 1 := Fintype.card_unique
  simpa [Ne, h2] using h1

section CyclesAndLength

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The equivalence relation of lying in the same cycle of `π`. -/
def sameCycleSetoid (π : Perm α) : Setoid α where
  r := π.SameCycle
  iseqv := ⟨SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Number of cycles of `π`, including fixed points (`κ(π)` in `signed.tex`). -/
noncomputable def cycleCount (π : Perm α) : ℕ :=
  letI := Classical.decRel (sameCycleSetoid π).r
  Fintype.card (Quotient (sameCycleSetoid π))

/-- Transposition length `ℓ(π) = n - κ(π)`. -/
noncomputable def transpLen (π : Perm α) : ℕ :=
  Fintype.card α - cycleCount π

/-- Helper: on a finite type, `SameCycle π x y` is equivalent to `∃ k : ℕ, (π ^ k) x = y`. -/
lemma sameCycle_iff_exists_nat_pow (π : Perm α) (x y : α) :
    π.SameCycle x y ↔ ∃ k : ℕ, (π ^ k) x = y := by
  constructor
  · rintro ⟨k, hk⟩
    have hfin : IsOfFinOrder π := isOfFinOrder_of_finite π
    have hord_pos : 0 < orderOf π := hfin.orderOf_pos
    have hord_zpos : (0 : ℤ) < (orderOf π : ℤ) := by exact_mod_cast hord_pos
    let m : ℕ := (k % (orderOf π : ℤ)).toNat
    have hm_cast : (m : ℤ) = k % (orderOf π : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k hord_zpos.ne')
    refine ⟨m, ?_⟩
    have hpow : π ^ k = π ^ m := by
      have hdiv : (orderOf π : ℤ) * (k / (orderOf π : ℤ)) + (m : ℤ) = k := by
        rw [hm_cast]; exact Int.mul_ediv_add_emod k (orderOf π : ℤ)
      rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
    rw [← hpow]
    exact hk
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by simpa using hk⟩

lemma cycleCount_le_card (π : Perm α) : cycleCount π ≤ Fintype.card α := by
  classical
  unfold cycleCount
  exact Fintype.card_le_of_surjective (Quotient.mk (sameCycleSetoid π)) Quotient.mk_surjective

lemma cycleCount_add_transpLen (π : Perm α) :
    cycleCount π + transpLen π = Fintype.card α := by
  unfold transpLen
  exact Nat.add_sub_of_le (cycleCount_le_card π)

lemma cycleCount_one : cycleCount (1 : Perm α) = Fintype.card α := by
  classical
  unfold cycleCount
  refine Fintype.card_congr (Equiv.ofBijective (Quotient.mk (sameCycleSetoid (1 : Perm α))) ⟨?_, Quotient.mk_surjective⟩).symm
  intro x y hxy
  have hsc : (1 : Perm α).SameCycle x y := Quotient.exact hxy
  rcases hsc with ⟨k, hk⟩
  simpa using hk

@[simp] lemma transpLen_one : transpLen (1 : Perm α) = 0 := by
  unfold transpLen
  rw [cycleCount_one, Nat.sub_self]

lemma transpLen_eq_zero_iff (π : Perm α) : transpLen π = 0 ↔ π = 1 := by
  constructor
  · intro h
    have hcard : cycleCount π = Fintype.card α := by
      have h1 := cycleCount_add_transpLen π
      omega
    classical
    have hbij : Function.Bijective (Quotient.mk (sameCycleSetoid π)) := by
      rw [Fintype.bijective_iff_surjective_and_card]
      exact ⟨Quotient.mk_surjective, by simpa [cycleCount] using hcard.symm⟩
    ext x
    have hsc : π.SameCycle x (π x) := ⟨1, by simp⟩
    have hq : Quotient.mk (sameCycleSetoid π) x = Quotient.mk (sameCycleSetoid π) (π x) :=
      Quotient.sound hsc
    exact (hbij.1 hq).symm
  · rintro rfl
    exact transpLen_one

lemma cycleCount_pos [Nonempty α] (π : Perm α) : 1 ≤ cycleCount π := by
  classical
  unfold cycleCount
  have : Nonempty (Quotient (sameCycleSetoid π)) :=
    Nonempty.map (Quotient.mk (sameCycleSetoid π)) ‹Nonempty α›
  exact Fintype.card_pos

lemma transpLen_le_card_sub_one [Nonempty α] (π : Perm α) :
    transpLen π ≤ Fintype.card α - 1 := by
  unfold transpLen
  have := cycleCount_pos π
  omega

lemma transpLen_le_card (π : Perm α) : transpLen π ≤ Fintype.card α :=
  Nat.sub_le _ _

/-- Equivalence-invariance of `cycleCount` and `transpLen`. -/
lemma cycleCount_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) :
    cycleCount (e.permCongr π) = cycleCount π := by
  classical
  have hpow : ∀ k : ℕ, (e.permCongr π) ^ k = e.permCongr (π ^ k) := by
    intro k
    induction k with
    | zero => ext x; simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ih]
      ext x
      simp [Equiv.permCongr_apply]
  unfold cycleCount
  refine Fintype.card_congr ?_
  refine Quotient.congr e.symm ?_
  intro x y
  change (e.permCongr π).SameCycle x y ↔ π.SameCycle (e.symm x) (e.symm y)
  rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hpow k] at hk
    simpa [Equiv.permCongr_apply] using congrArg e.symm hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hpow k]
    simpa [Equiv.permCongr_apply] using congrArg e hk

lemma transpLen_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) :
    transpLen (e.permCongr π) = transpLen π := by
  unfold transpLen
  rw [cycleCount_permCongr e π, Fintype.card_congr e]

/-- Conjugation-invariance of `transpLen` (centrality of `Θ_{n,s}`). -/
lemma transpLen_conj (σ π : Perm α) : transpLen (σ * π * σ⁻¹) = transpLen π := by
  have h : σ * π * σ⁻¹ = σ.permCongr π := by
    ext x
    simp
  rw [h, transpLen_permCongr]

/-- Every permutation satisfies `|support π| ≤ 2 * ℓ(π)`. -/
lemma card_support_le_two_mul_transpLen (π : Perm α) :
    π.support.card ≤ 2 * transpLen π := by
  classical
  -- Partition `Quotient (sameCycleSetoid π)` into fixed-point orbits and non-fixed orbits.
  let Q := Quotient (sameCycleSetoid π)
  let mk : α → Q := Quotient.mk (sameCycleSetoid π)
  let fixedSet : Finset α := Finset.univ.filter (fun x => π x = x)
  let fixedQ : Finset Q := fixedSet.image mk
  let movedQ : Finset Q := Finset.univ \ fixedQ
  -- `mk` is injective on `fixedSet`:
  have hfixed_card : fixedQ.card = fixedSet.card := by
    rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, fixedSet] at hx hy
    have hsc : π.SameCycle x y := Quotient.exact hxy
    rw [sameCycle_iff_exists_nat_pow] at hsc
    rcases hsc with ⟨k, hk⟩
    have hfix : ∀ m : ℕ, (π ^ m) x = x := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hx]
    rw [hfix k] at hk
    exact hk
  -- Every `q ∈ movedQ` has fiber of size `≥ 2` inside `π.support`:
  have hfiber_ge_two : ∀ q ∈ movedQ,
      2 ≤ (π.support.filter (fun x => mk x = q)).card := by
    intro q hq
    rcases Quotient.exists_rep q with ⟨x, rfl⟩
    have hx_not_fix : π x ≠ x := by
      intro hfx
      have hmem : mk x ∈ fixedQ :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩
      exact (Finset.mem_sdiff.mp hq).2 hmem
    have hpx_not_fix : π (π x) ≠ π x := fun h => hx_not_fix (π.injective h)
    have hsub : ({x, π x} : Finset α) ⊆ π.support.filter (fun y => mk y = mk x) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter, Perm.mem_support]
      rcases hy with rfl | rfl
      · exact ⟨hx_not_fix, rfl⟩
      · exact ⟨hpx_not_fix, Quotient.sound ⟨-1, by simp⟩⟩
    calc 2 = ({x, π x} : Finset α).card := (Finset.card_pair hx_not_fix.symm).symm
      _ ≤ (π.support.filter (fun y => mk y = mk x)).card := Finset.card_le_card hsub
  -- Summing fiber sizes over `movedQ` is at most `π.support.card`:
  have hsum_le : ∑ q ∈ movedQ, (π.support.filter (fun x => mk x = q)).card ≤ π.support.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
      exact (Finset.mem_filter.mp hxq).1
    · intro q₁ _ q₂ _ hne
      change _root_.Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have h2moved : 2 * movedQ.card ≤ π.support.card := by
    calc 2 * movedQ.card = ∑ _q ∈ movedQ, 2 := by simp [mul_comm]
      _ ≤ ∑ q ∈ movedQ, (π.support.filter (fun x => mk x = q)).card :=
          Finset.sum_le_sum hfiber_ge_two
      _ ≤ π.support.card := hsum_le
  -- `cycleCount π = fixedQ.card + movedQ.card` and `Fintype.card α = fixedSet.card + π.support.card`.
  have hQcard : cycleCount π = fixedQ.card + movedQ.card := by
    have : fixedQ.card + movedQ.card = Fintype.card Q := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    simpa [cycleCount, Q] using this.symm
  have hαcard : Fintype.card α = fixedSet.card + π.support.card := by
    have hdisj : Disjoint fixedSet π.support := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Perm.mem_support.mp hx2) (Finset.mem_filter.mp hx1).2
    have hunion : fixedSet ∪ π.support = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Perm.mem_support, fixedSet]
      tauto
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have htl : transpLen π = π.support.card - movedQ.card := by
    unfold transpLen
    omega
  omega

/-! ### Single-edge contraction bijections -/

/-- Restricting a permutation fixing `u` to `{x // x ≠ u}`. -/
def restrictFixed (π : Perm α) (u : α) (hu : π u = u) : Perm {x : α // x ≠ u} :=
  π.subtypePerm (fun x => by
    constructor
    · intro hpx hx
      exact hpx (by rw [hx, hu])
    · intro hx hpx
      exact hx (π.injective (hpx.trans hu.symm)))

@[simp] lemma restrictFixed_apply (π : Perm α) (u : α) (hu : π u = u)
    (x : {x : α // x ≠ u}) :
    (restrictFixed π u hu x : α) = π x := rfl

/-- Extending a permutation on `{x // x ≠ u}` to `α` by fixing `u`. -/
def extendFixed (u : α) (π' : Perm {x : α // x ≠ u}) : Perm α :=
  Perm.ofSubtype π'

@[simp] lemma extendFixed_self (u : α) (π' : Perm {x : α // x ≠ u}) :
    extendFixed u π' u = u := by
  unfold extendFixed
  exact Perm.ofSubtype_apply_of_not_mem π' (by simp)

@[simp] lemma extendFixed_of_ne (u : α) (π' : Perm {x : α // x ≠ u})
    {x : α} (hx : x ≠ u) :
    extendFixed u π' x = (π' ⟨x, hx⟩ : α) := by
  unfold extendFixed
  exact Perm.ofSubtype_apply_of_mem π' (show x ≠ u from hx)

lemma restrictFixed_extendFixed (u : α) (π' : Perm {x : α // x ≠ u}) :
    restrictFixed (extendFixed u π') u (extendFixed_self u π') = π' := by
  ext ⟨x, hx⟩
  exact extendFixed_of_ne u π' hx

lemma extendFixed_restrictFixed (π : Perm α) (u : α) (hu : π u = u) :
    extendFixed u (restrictFixed π u hu) = π := by
  ext x
  by_cases hx : x = u
  · subst hx; simp [hu]
  · simp [hx]

/-- Fixed-point removal preserves `transpLen`: `transpLen (restrictFixed π u hu) = transpLen π`. -/
lemma transpLen_restrictFixed (π : Perm α) (u : α) (hu : π u = u) :
    transpLen (restrictFixed π u hu) = transpLen π := by
  classical
  let π' := restrictFixed π u hu
  have hpow : ∀ (k : ℕ) (x : {x : α // x ≠ u}), ((π' ^ k) x : α) = (π ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      simp only [pow_succ', Perm.mul_apply, π', restrictFixed_apply, ih]
  have hsc_iff : ∀ x y : {x : α // x ≠ u},
      π'.SameCycle x y ↔ π.SameCycle x y := by
    intro x y
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hpow k x, hk]⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      rw [hpow k x, hk]
  have hsc_u : ∀ x : α, π.SameCycle x u ↔ x = u := by
    intro x
    constructor
    · intro h
      rw [sameCycle_iff_exists_nat_pow] at h
      rcases h with ⟨k, hk⟩
      have hfix : ∀ m : ℕ, (π ^ m) u = u := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hu]
      exact (π ^ k).injective (hk.trans (hfix k).symm)
    · rintro rfl; exact SameCycle.refl π _
  -- Build equivalence `Quotient (sameCycleSetoid π) ≃ Option (Quotient (sameCycleSetoid π'))`.
  have hcc : cycleCount π = cycleCount π' + 1 := by
    unfold cycleCount
    let toFun : Quotient (sameCycleSetoid π) → Option (Quotient (sameCycleSetoid π')) :=
      Quotient.lift
        (fun x => if hx : x = u then none else some (Quotient.mk (sameCycleSetoid π') ⟨x, hx⟩))
        (by
          intro x y hxy
          by_cases hx : x = u
          · have hy : y = u := by
              have := (hsc_u y).mp (SameCycle.symm (hx ▸ hxy))
              exact this
            simp [hx, hy]
          · have hy : y ≠ u := fun hy => hx ((hsc_u x).mp (hy ▸ hxy))
            simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
            exact Quotient.sound ((hsc_iff ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy))
    let invFun : Option (Quotient (sameCycleSetoid π')) → Quotient (sameCycleSetoid π)
      | none => Quotient.mk (sameCycleSetoid π) u
      | some q => Quotient.lift (fun x : {x : α // x ≠ u} => Quotient.mk (sameCycleSetoid π) x.1)
          (fun x y hxy => Quotient.sound ((hsc_iff x y).mp hxy)) q
    have hcard := Fintype.card_congr (Equiv.mk toFun invFun
      (by
        intro q
        rcases Quotient.exists_rep q with ⟨x, rfl⟩
        by_cases hx : x = u
        · subst hx; simp [toFun, invFun]
        · simp [toFun, invFun, hx])
      (by
        rintro (_ | q)
        · simp [toFun, invFun]
        · rcases Quotient.exists_rep q with ⟨⟨x, hx⟩, rfl⟩
          simp [toFun, invFun, hx]))
    simpa [Fintype.card_option] using hcard
  have hcardα : Fintype.card {x : α // x ≠ u} = Fintype.card α - 1 := card_subtype_ne u
  have hposα : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨u⟩
  change Fintype.card {x : α // x ≠ u} - cycleCount π' = Fintype.card α - cycleCount π
  omega

/-- Contracting a single non-fixed edge `π u = v` (`u ≠ v`):
`σ = swap u v * π` fixes `u`, and its restriction `σ'` to `{x // x ≠ u}` satisfies
`transpLen π = transpLen σ' + 1`. -/
lemma swap_mul_fixes (π : Perm α) {u v : α} (huv : π u = v) :
    (Equiv.swap u v * π) u = u := by
  simp [Perm.mul_apply, huv]

lemma swap_mul_apply_of_ne (π : Perm α) {u v : α} (huv : π u = v) {x : α} (hx : x ≠ u) :
    (Equiv.swap u v * π) x = if π x = u then v else π x := by
  simp only [Perm.mul_apply]
  by_cases hpx : π x = u
  · simp [hpx]
  · have hpxv : π x ≠ v := fun h => hx (π.injective (h.trans huv.symm))
    simp [hpx, Equiv.swap_apply_of_ne_of_ne hpx hpxv]

lemma transpLen_contractEdge (π : Perm α) {u v : α} (huv : π u = v) (hne : u ≠ v) :
    transpLen π =
      transpLen (restrictFixed (Equiv.swap u v * π) u (swap_mul_fixes π huv)) + 1 := by
  classical
  let σ : Perm α := Equiv.swap u v * π
  let hσu : σ u = u := swap_mul_fixes π huv
  let σ' : Perm {x : α // x ≠ u} := restrictFixed σ u hσu
  have hpowσ : ∀ (k : ℕ) (x : {x : α // x ≠ u}), ((σ' ^ k) x : α) = (σ ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      simp only [pow_succ', Perm.mul_apply, restrictFixed_apply, ih, σ']
  -- Step 1: For all `x, y ≠ u`, `σ'.SameCycle x y ↔ π.SameCycle x y`.
  have hsc_iff : ∀ x y : {x : α // x ≠ u}, σ'.SameCycle x y ↔ π.SameCycle x y := by
    intro x y
    constructor
    · intro h
      rw [sameCycle_iff_exists_nat_pow] at h
      rcases h with ⟨k, hk⟩
      have hstep : ∀ z : {x : α // x ≠ u}, π.SameCycle z.1 (σ' z).1 := by
        intro z
        change π.SameCycle z.1 (σ z.1)
        rw [swap_mul_apply_of_ne π huv z.2]
        split_ifs with hz
        · refine ⟨2, ?_⟩
          simp [pow_two, hz, huv]
        · exact ⟨1, by simp⟩
      have hind : ∀ (m : ℕ) (z : {x : α // x ≠ u}), π.SameCycle z.1 ((σ' ^ m) z).1 := by
        intro m
        induction m with
        | zero => intro z; simpa using SameCycle.refl π z.1
        | succ m ih =>
          intro z
          rw [pow_succ', Perm.mul_apply]
          exact SameCycle.trans (ih z) (hstep ((σ' ^ m) z))
      have hres := hind k x
      rw [hk] at hres
      exact hres
    · intro h
      rw [sameCycle_iff_exists_nat_pow] at h
      rcases h with ⟨k, hk⟩
      -- Strong induction on `k` generalizing `x`:
      induction k using Nat.strong_induction_on generalizing x with
      | _ k ih =>
        cases k with
        | zero =>
          have hxy : x = y := Subtype.ext (by simpa using hk)
          rw [hxy]
        | succ k =>
          rw [pow_succ, Perm.mul_apply] at hk
          by_cases hpx : π x.1 = u
          · -- Since `(π ^ k) u = y.1 ≠ u`, we must have `k ≥ 1`.
            cases k with
            | zero =>
              exfalso
              exact y.2 (by simpa [hpx] using hk.symm)
            | succ k' =>
              rw [hpx, pow_succ, Perm.mul_apply, huv] at hk
              have hv : v ≠ u := hne.symm
              have hσx : σ' x = ⟨v, hv⟩ := Subtype.ext (by
                change σ x.1 = v
                rw [swap_mul_apply_of_ne π huv x.2]
                simp [hpx])
              have h1 : σ'.SameCycle x ⟨v, hv⟩ := ⟨1, by simpa using hσx⟩
              have h2 : σ'.SameCycle ⟨v, hv⟩ y := ih k' (by omega) ⟨v, hv⟩ hk
              exact SameCycle.trans h1 h2
          · have hσx : σ' x = ⟨π x.1, hpx⟩ := Subtype.ext (by
              change σ x.1 = π x.1
              rw [swap_mul_apply_of_ne π huv x.2]
              simp [hpx])
            have h1 : σ'.SameCycle x ⟨π x.1, hpx⟩ := ⟨1, by simpa using hσx⟩
            have h2 : σ'.SameCycle ⟨π x.1, hpx⟩ y := ih k (by omega) ⟨π x.1, hpx⟩ hk
            exact SameCycle.trans h1 h2
  -- Step 2: `cycleCount σ' = cycleCount π`, because `u` is in the same `π`-cycle as `v ≠ u`.
  have hcc : cycleCount σ' = cycleCount π := by
    unfold cycleCount
    have hv : v ≠ u := hne.symm
    let toFun : Quotient (sameCycleSetoid σ') → Quotient (sameCycleSetoid π) :=
      Quotient.lift (fun x : {x : α // x ≠ u} => Quotient.mk (sameCycleSetoid π) x.1)
        (fun x y hxy => Quotient.sound ((hsc_iff x y).mp hxy))
    let invFun : Quotient (sameCycleSetoid π) → Quotient (sameCycleSetoid σ') :=
      Quotient.lift
        (fun x : α => if hx : x = u then Quotient.mk (sameCycleSetoid σ') ⟨v, hv⟩
          else Quotient.mk (sameCycleSetoid σ') ⟨x, hx⟩)
        (by
          intro x y hxy
          have hvu : π.SameCycle u v := ⟨1, by simpa using huv⟩
          by_cases hx : x = u
          · by_cases hy : y = u
            · simp [hx, hy]
            · simp only [hx, hy, ↓reduceDIte]
              apply Quotient.sound
              change σ'.SameCycle ⟨v, hv⟩ ⟨y, hy⟩
              rw [hsc_iff]
              exact SameCycle.trans hvu.symm (hx ▸ hxy)
          · by_cases hy : y = u
            · simp only [hx, hy, ↓reduceDIte]
              apply Quotient.sound
              change σ'.SameCycle ⟨x, hx⟩ ⟨v, hv⟩
              rw [hsc_iff]
              exact SameCycle.trans (hy ▸ hxy) hvu
            · simp only [hx, hy, ↓reduceDIte]
              exact Quotient.sound ((hsc_iff ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy))
    refine Fintype.card_congr (Equiv.mk toFun invFun ?_ ?_)
    · intro q
      rcases Quotient.exists_rep q with ⟨⟨x, hx⟩, rfl⟩
      simp [toFun, invFun, hx]
    · intro q
      rcases Quotient.exists_rep q with ⟨x, rfl⟩
      by_cases hx : x = u
      · subst hx
        simp only [invFun, toFun, ↓reduceDIte, Quotient.lift_mk]
        exact Quotient.sound (SameCycle.symm ⟨1, by simpa using huv⟩)
      · simp [toFun, invFun, hx]
  have hcardα : Fintype.card {x : α // x ≠ u} = Fintype.card α - 1 := card_subtype_ne u
  have hposα : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨u⟩
  have hle : cycleCount σ' ≤ Fintype.card {x : α // x ≠ u} := cycleCount_le_card σ'
  change Fintype.card α - cycleCount π = (Fintype.card {x : α // x ≠ u} - cycleCount σ') + 1
  rw [← hcc]
  omega

/-! ### Length generating polynomial `F_q(z)` -/

/-- The length-generating polynomial of all permutations on `α` is `prodPoly (Fintype.card α)`. -/
theorem sum_X_pow_transpLen :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α], Fintype.card α = n →
      ∑ π : Perm α, (Polynomial.X : Polynomial ℤ) ^ transpLen π = prodPoly n
  | 0, α, _, _, hcard => by
    have hE : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have huniv : (Finset.univ : Finset (Perm α)) = {1} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext x; exact (hE.false x).elim
    rw [huniv, Finset.sum_singleton]
    simp
  | n + 1, α, _, _, hcard => by
    have hne_α : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u⟩ := hne_α
    -- Partition `Perm α` by the image `v = π u`.
    have hpart :
        ∑ π : Perm α, (Polynomial.X : Polynomial ℤ) ^ transpLen π =
        ∑ v : α, ∑ π ∈ Finset.univ.filter (fun π : Perm α => π u = v),
          (Polynomial.X : Polynomial ℤ) ^ transpLen π := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Perm α => π u)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    have hcard_sub : Fintype.card {x : α // x ≠ u} = n := by
      rw [card_subtype_ne u, hcard]; omega
    have ih := sum_X_pow_transpLen n (α := {x : α // x ≠ u}) hcard_sub
    have hfiber : ∀ v : α,
        ∑ π ∈ Finset.univ.filter (fun π : Perm α => π u = v),
          (Polynomial.X : Polynomial ℤ) ^ transpLen π =
        if v = u then prodPoly n else Polynomial.X * prodPoly n := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        rw [← ih]
        refine Finset.sum_bij (fun π hπ => restrictFixed π v (Finset.mem_filter.mp hπ).2)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro π₁ hπ₁ π₂ hπ₂ heq
          have h1 := (Finset.mem_filter.mp hπ₁).2
          have h2 := (Finset.mem_filter.mp hπ₂).2
          rw [← extendFixed_restrictFixed π₁ v h1, ← extendFixed_restrictFixed π₂ v h2, heq]
        · intro π' _
          exact ⟨extendFixed v π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendFixed_self v π'⟩,
            restrictFixed_extendFixed v π'⟩
        · intro π hπ
          rw [transpLen_restrictFixed π v (Finset.mem_filter.mp hπ).2]
      · simp only [hvu, ↓reduceIte]
        rw [← ih, Finset.mul_sum]
        refine Finset.sum_bij
          (fun π hπ => restrictFixed (Equiv.swap u v * π) u (swap_mul_fixes π (Finset.mem_filter.mp hπ).2))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro π₁ hπ₁ π₂ hπ₂ heq
          have h1 := (Finset.mem_filter.mp hπ₁).2
          have h2 := (Finset.mem_filter.mp hπ₂).2
          have hs : Equiv.swap u v * π₁ = Equiv.swap u v * π₂ := by
            rw [← extendFixed_restrictFixed (Equiv.swap u v * π₁) u (swap_mul_fixes π₁ h1),
                ← extendFixed_restrictFixed (Equiv.swap u v * π₂) u (swap_mul_fixes π₂ h2), heq]
          exact mul_left_cancel hs
        · intro π' _
          let π : Perm α := Equiv.swap u v * extendFixed u π'
          have hπu : π u = v := by
            simp [π, Perm.mul_apply, extendFixed_self]
          refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπu⟩, ?_⟩
          have hmul : Equiv.swap u v * π = extendFixed u π' := by
            simp [π, ← mul_assoc]
          ext ⟨x, hx⟩
          simp [restrictFixed_apply, hmul, extendFixed_of_ne u π' hx]
        · intro π hπ
          rw [transpLen_contractEdge π (Finset.mem_filter.mp hπ).2 (Ne.symm hvu), pow_succ']
    have hsum_v :
        ∑ v : α, (if v = u then prodPoly n else Polynomial.X * prodPoly n) =
        prodPoly n + (n : Polynomial ℤ) * (Polynomial.X * prodPoly n) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have h1 : (Finset.univ.filter (fun v : α => v = u)).card = 1 := by
        rw [Finset.filter_eq']
        simp
      have h2 : (Finset.univ.filter (fun v : α => ¬ v = u)).card = n := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
          (p := fun v => v = u)
        rw [h1, Finset.card_univ, hcard] at this
        omega
      rw [h1, h2]
      simp [nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun v _ => hfiber v), hsum_v, prodPoly_succ]
    simp only [Polynomial.C_eq_natCast]
    ring

/-- The number of permutations in `Perm α` of transposition length `k` equals
`([z^k] prodPoly (Fintype.card α))`. -/
lemma card_filter_transpLen_eq_coeff (k : ℕ) :
    ((Finset.univ.filter (fun π : Perm α => transpLen π = k)).card : ℤ) =
      (prodPoly (Fintype.card α)).coeff k := by
  have h := congrArg (fun P : Polynomial ℤ => P.coeff k)
    (sum_X_pow_transpLen (Fintype.card α) (α := α) rfl)
  rw [coeff_finset_sum_eq] at h
  simp only [Polynomial.coeff_X_pow] at h
  rw [← h, Finset.sum_boole]
  congr 2
  ext π
  simp [eq_comm]

/-! ### Partial-map extensions and acyclic contraction -/

/-- Set of permutations extending a prescribed partial injection `a i ↦ b i` (`i : Fin s`). -/
def extPerm {s : ℕ} (a b : Fin s ↪ α) : Finset (Perm α) :=
  Finset.univ.filter (fun π : Perm α => ∀ i : Fin s, π (a i) = b i)

/-- The directed edge relation of a partial injection `(a, b)`. -/
def partialEdge {s : ℕ} (a b : Fin s ↪ α) (x y : α) : Prop :=
  ∃ i : Fin s, a i = x ∧ b i = y

/-- A partial injection is acyclic (has no closed directed cycles). -/
def NoClosedCycle {s : ℕ} (a b : Fin s ↪ α) : Prop :=
  ∀ x : α, ¬ Relation.TransGen (partialEdge a b) x x

/-- Contraction of the last edge `u ↦ v` (`u ≠ v`) of a partial injection of size `s + 1`. -/
def contractMaps {s : ℕ} (a b : Fin (s + 1) ↪ α) (hne : a (Fin.last s) ≠ b (Fin.last s)) :
    (Fin s ↪ {x : α // x ≠ a (Fin.last s)}) × (Fin s ↪ {x : α // x ≠ a (Fin.last s)}) :=
  let u := a (Fin.last s)
  let v := b (Fin.last s)
  let a' : Fin s ↪ {x : α // x ≠ u} :=
    ⟨fun i => ⟨a i.castSucc, fun h => (Fin.castSucc_lt_last i).ne (a.injective h)⟩,
      fun i j h => Fin.castSucc_injective s (a.injective (congrArg Subtype.val h))⟩
  let b' : Fin s ↪ {x : α // x ≠ u} :=
    ⟨fun i => ⟨if b i.castSucc = u then v else b i.castSucc, by
        split_ifs with hb
        · exact hne.symm
        · exact hb⟩,
      by
        intro i j h
        have hv := congrArg Subtype.val h
        dsimp at hv
        have hbi : b i.castSucc ≠ v := fun hb => (Fin.castSucc_lt_last i).ne (b.injective hb)
        have hbj : b j.castSucc ≠ v := fun hb => (Fin.castSucc_lt_last j).ne (b.injective hb)
        split_ifs at hv with hi hj
        · exact Fin.castSucc_injective s (b.injective (hi.trans hj.symm))
        · exact (hbj hv.symm).elim
        · exact (hbi hv).elim
        · exact Fin.castSucc_injective s (b.injective hv)⟩
  (a', b')

omit [Fintype α] in
lemma noClosedCycle_contract {s : ℕ} (a b : Fin (s + 1) ↪ α)
    (hne : a (Fin.last s) ≠ b (Fin.last s)) (hnc : NoClosedCycle a b) :
    NoClosedCycle (contractMaps a b hne).1 (contractMaps a b hne).2 := by
  let u := a (Fin.last s)
  let v := b (Fin.last s)
  have hstep : ∀ x y : {x : α // x ≠ u},
      partialEdge (contractMaps a b hne).1 (contractMaps a b hne).2 x y →
      Relation.TransGen (partialEdge a b) x.1 y.1 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨i, hai, hbi⟩
    have ha : a i.castSucc = x := congrArg Subtype.val hai
    have hb : (if b i.castSucc = u then v else b i.castSucc) = y := congrArg Subtype.val hbi
    split_ifs at hb with hbu
    · -- `x → u → v = y` is a 2-step path in `partialEdge a b`!
      exact Relation.TransGen.trans
        (Relation.TransGen.single ⟨i.castSucc, ha, hbu⟩)
        (Relation.TransGen.single ⟨Fin.last s, rfl, hb⟩)
    · exact Relation.TransGen.single ⟨i.castSucc, ha, hb⟩
  intro x hcyc
  have hlift : ∀ z : {x : α // x ≠ u},
      Relation.TransGen (partialEdge (contractMaps a b hne).1 (contractMaps a b hne).2) x z →
      Relation.TransGen (partialEdge a b) x.1 z.1 := by
    intro z hxz
    induction hxz with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact Relation.TransGen.trans ih (hstep _ _ h)
  exact hnc x.1 (hlift x hcyc)

/-- Core generating-polynomial theorem for partial-map extensions (Section 2, proof of Theorem 2.1):
For every `a, b : Fin s ↪ α`, there exists `c ≤ s` such that
`∑ π ∈ extPerm a b, X^(transpLen π) = X^(s - c) * prodPoly (Fintype.card α - s)`.
Moreover, if `NoClosedCycle a b`, then `c = 0`. -/
theorem extPerm_length_poly :
    ∀ (s : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (a b : Fin s ↪ α),
      (∃ c ≤ s,
        ∑ π ∈ extPerm a b, (Polynomial.X : Polynomial ℤ) ^ transpLen π =
          Polynomial.X ^ (s - c) * prodPoly (Fintype.card α - s)) ∧
      (NoClosedCycle a b →
        ∑ π ∈ extPerm a b, (Polynomial.X : Polynomial ℤ) ^ transpLen π =
          Polynomial.X ^ s * prodPoly (Fintype.card α - s))
  | 0, α, _, _, a, b => by
    have hext : extPerm a b = Finset.univ := by
      ext π; simp [extPerm]
    rw [hext, sum_X_pow_transpLen (Fintype.card α) (α := α) rfl]
    refine ⟨⟨0, le_rfl, by simp⟩, fun _ => by simp⟩
  | s + 1, α, _, _, a, b => by
    let u := a (Fin.last s)
    let v := b (Fin.last s)
    have hcard_sub : Fintype.card {x : α // x ≠ u} = Fintype.card α - 1 := card_subtype_ne u
    have hsub_s : Fintype.card {x : α // x ≠ u} - s = Fintype.card α - (s + 1) := by omega
    by_cases huv : u = v
    · -- Self-loop `u ↦ u`: remove `u`, preserving `transpLen`.
      let a' : Fin s ↪ {x : α // x ≠ u} :=
        ⟨fun i => ⟨a i.castSucc, fun h => (Fin.castSucc_lt_last i).ne (a.injective h)⟩,
          fun i j h => Fin.castSucc_injective s (a.injective (congrArg Subtype.val h))⟩
      let b' : Fin s ↪ {x : α // x ≠ u} :=
        ⟨fun i => ⟨b i.castSucc, fun h => (Fin.castSucc_lt_last i).ne (b.injective (h.trans huv))⟩,
          fun i j h => Fin.castSucc_injective s (b.injective (congrArg Subtype.val h))⟩
      have hbij :
          ∑ π ∈ extPerm a b, (Polynomial.X : Polynomial ℤ) ^ transpLen π =
          ∑ π' ∈ extPerm a' b', (Polynomial.X : Polynomial ℤ) ^ transpLen π' := by
        refine Finset.sum_bij
          (fun π hπ => restrictFixed π u (by
            have := (Finset.mem_filter.mp hπ).2 (Fin.last s)
            simpa [u, v, huv] using this))
          ?_ ?_ ?_ ?_
        · intro π hπ
          rw [extPerm, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i => Subtype.ext ?_⟩
          exact (Finset.mem_filter.mp hπ).2 i.castSucc
        · intro π₁ hπ₁ π₂ hπ₂ heq
          have h1 : π₁ u = u := by simpa [u, v, huv] using (Finset.mem_filter.mp hπ₁).2 (Fin.last s)
          have h2 : π₂ u = u := by simpa [u, v, huv] using (Finset.mem_filter.mp hπ₂).2 (Fin.last s)
          rw [← extendFixed_restrictFixed π₁ u h1, ← extendFixed_restrictFixed π₂ u h2, heq]
        · intro π' hπ'
          refine ⟨extendFixed u π', ?_, restrictFixed_extendFixed u π'⟩
          rw [extPerm, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i => ?_⟩
          refine Fin.lastCases ?_ ?_ i
          · simpa [u, v, huv] using extendFixed_self u π'
          · intro j
            have hne : a j.castSucc ≠ u := fun h => (Fin.castSucc_lt_last j).ne (a.injective h)
            rw [extendFixed_of_ne u π' hne]
            exact congrArg Subtype.val ((Finset.mem_filter.mp hπ').2 j)
        · intro π hπ
          have hu : π u = u := by simpa [u, v, huv] using (Finset.mem_filter.mp hπ).2 (Fin.last s)
          rw [transpLen_restrictFixed π u hu]
      obtain ⟨⟨c', hc'le, hc'eq⟩, _⟩ := extPerm_length_poly s a' b'
      rw [hbij, hc'eq, hsub_s]
      refine ⟨⟨c' + 1, by omega, by
        have : s + 1 - (c' + 1) = s - c' := by omega
        rw [this]⟩, fun hnc => ?_⟩
      -- Impossible for `NoClosedCycle a b` when `u = v`!
      exfalso
      exact hnc u (Relation.TransGen.single ⟨Fin.last s, rfl, huv.symm⟩)
    · -- Non-loop edge `u ↦ v` (`u ≠ v`): contract `u ↦ v`, shifting `transpLen` by `+1`.
      let a' := (contractMaps a b huv).1
      let b' := (contractMaps a b huv).2
      have hbij :
          ∑ π ∈ extPerm a b, (Polynomial.X : Polynomial ℤ) ^ transpLen π =
          Polynomial.X * ∑ π' ∈ extPerm a' b', (Polynomial.X : Polynomial ℤ) ^ transpLen π' := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij
          (fun π hπ => restrictFixed (Equiv.swap u v * π) u
            (swap_mul_fixes π ((Finset.mem_filter.mp hπ).2 (Fin.last s))))
          ?_ ?_ ?_ ?_
        · intro π hπ
          have hπ_all := (Finset.mem_filter.mp hπ).2
          have hπu : π u = v := hπ_all (Fin.last s)
          rw [extPerm, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i => Subtype.ext ?_⟩
          change (Equiv.swap u v * π) (a i.castSucc) = if b i.castSucc = u then v else b i.castSucc
          have hne : a i.castSucc ≠ u := fun h => (Fin.castSucc_lt_last i).ne (a.injective h)
          rw [swap_mul_apply_of_ne π hπu hne, hπ_all i.castSucc]
        · intro π₁ hπ₁ π₂ hπ₂ heq
          have h1 := (Finset.mem_filter.mp hπ₁).2 (Fin.last s)
          have h2 := (Finset.mem_filter.mp hπ₂).2 (Fin.last s)
          have hs : Equiv.swap u v * π₁ = Equiv.swap u v * π₂ := by
            rw [← extendFixed_restrictFixed (Equiv.swap u v * π₁) u (swap_mul_fixes π₁ h1),
                ← extendFixed_restrictFixed (Equiv.swap u v * π₂) u (swap_mul_fixes π₂ h2), heq]
          exact mul_left_cancel hs
        · intro π' hπ'
          let π : Perm α := Equiv.swap u v * extendFixed u π'
          have hπu : π u = v := by simp [π, Perm.mul_apply, extendFixed_self]
          refine ⟨π, ?_, ?_⟩
          · rw [extPerm, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i => ?_⟩
            refine Fin.lastCases hπu (fun j => ?_) i
            have hne : a j.castSucc ≠ u := fun h => (Fin.castSucc_lt_last j).ne (a.injective h)
            have hπ'j : (π' (a' j) : α) = if b j.castSucc = u then v else b j.castSucc :=
              congrArg Subtype.val ((Finset.mem_filter.mp hπ').2 j)
            change Equiv.swap u v (extendFixed u π' (a j.castSucc)) = b j.castSucc
            rw [extendFixed_of_ne u π' hne]
            have : (π' ⟨a j.castSucc, hne⟩ : α) = if b j.castSucc = u then v else b j.castSucc := hπ'j
            rw [this]
            split_ifs with hbu
            · simp [hbu]
            · have hbv : b j.castSucc ≠ v := fun hb => (Fin.castSucc_lt_last j).ne (b.injective hb)
              exact Equiv.swap_apply_of_ne_of_ne hbu hbv
          · have hmul : Equiv.swap u v * π = extendFixed u π' := by simp [π, ← mul_assoc]
            ext ⟨x, hx⟩
            simp [restrictFixed_apply, hmul, extendFixed_of_ne u π' hx]
        · intro π hπ
          rw [transpLen_contractEdge π ((Finset.mem_filter.mp hπ).2 (Fin.last s)) huv, pow_succ']
      obtain ⟨⟨c', hc'le, hc'eq⟩, hnc_ih⟩ := extPerm_length_poly s a' b'
      rw [hbij]
      refine ⟨⟨c', by omega, ?_⟩, fun hnc => ?_⟩
      · rw [hc'eq, hsub_s, ← mul_assoc, ← pow_succ']
        have : s - c' + 1 = s + 1 - c' := by omega
        rw [this]
      · rw [hnc_ih (noClosedCycle_contract a b huv hnc), hsub_s, ← mul_assoc, ← pow_succ']

/-- Corollary for acyclic partial maps: every extension has `transpLen π ≥ s`, and
exactly one extension has `transpLen π = s`. -/
lemma extPerm_noClosedCycle_ge {s : ℕ} (a b : Fin s ↪ α) (hnc : NoClosedCycle a b) :
    (∀ π ∈ extPerm a b, s ≤ transpLen π) ∧
    (extPerm a b |>.filter (fun π => transpLen π = s)).card = 1 := by
  have hpoly := (extPerm_length_poly s a b).2 hnc
  constructor
  · intro π hπ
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
    have hrhs : (Polynomial.X ^ s * prodPoly (Fintype.card α - s)).coeff (transpLen π) = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ s ≤ transpLen π by omega]
    linarith
  · have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff s) hpoly
    rw [coeff_finset_sum_eq] at hcoeff
    simp only [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte,
      Nat.sub_self, prodPoly_coeff_zero] at hcoeff
    have hboole : ∑ τ ∈ extPerm a b, (if s = transpLen τ then (1 : ℤ) else 0) =
        ((extPerm a b |>.filter (fun π => transpLen π = s)).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 2
      ext τ
      simp [eq_comm]
    rw [hboole] at hcoeff
    exact_mod_cast hcoeff

end CyclesAndLength

end CanonicalSigned
