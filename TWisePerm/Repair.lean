import TWisePerm.Rounding
import TWisePerm.Frame

/-!
# Integer repair (Theorem 4.2 of the paper)

A positive exact law with a reserve on the support `G` of an integral signed design for `W²`,
rounding with dimension-controlled error, and an integer correction on the reserve.
-/

namespace TWisePerm

open Finset

/-- The integer `B = ⌊r^{3/2}/2⌋ = ⌊√(r³/4)⌋`. -/
def repairB (r : ℕ) : ℕ := Nat.sqrt (r ^ 3 / 4)

/-- The reserve budget `Z = H L + A B + (D - 1) A_d`, with `D = L / N`. -/
def repairZ (H L N r A Ad : ℕ) : ℕ := H * L + A * repairB r + (L / N - 1) * Ad

namespace KData

variable {X : Type*} [Fintype X] (D : KData X)

/-- A signed design exact on `W²` is exact on `W` (because `1 ∈ W`). -/
lemma sum_signed_e {γ : Type*} [Fintype γ] (G : γ → X) (a : γ → ℤ) (L : ℕ)
    (ha : ∀ i j, ∑ k, (a k : ℝ) * (D.e i (G k) * D.e j (G k)) =
      (L : ℝ) * (if i = j then 1 else 0)) (i : Fin D.r) :
    ∑ k, (a k : ℝ) * D.e i (G k) = (L : ℝ) * D.xbar i := by
  have h1 : ∀ k, (a k : ℝ) * D.e i (G k) =
      ∑ j, D.xbar j * ((a k : ℝ) * (D.e i (G k) * D.e j (G k))) := by
    intro k
    have := D.one_eq_comb_xbar (G k)
    calc (a k : ℝ) * D.e i (G k) = (a k : ℝ) * D.e i (G k) * ∑ j, D.xbar j * D.e j (G k) := by
          rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; congr 1; funext j; ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ha]
  simp [mul_comm]

/-- Kernel reproduction against a signed design exact on `W²`. -/
lemma sum_signed_K_e {γ : Type*} [Fintype γ] (G : γ → X) (a : γ → ℤ) (L : ℕ)
    (ha : ∀ i j, ∑ k, (a k : ℝ) * (D.e i (G k) * D.e j (G k)) =
      (L : ℝ) * (if i = j then 1 else 0)) (h : X) (i : Fin D.r) :
    ∑ k, (a k : ℝ) * (D.K (G k) h * D.e i (G k)) = (L : ℝ) * D.e i h := by
  have h1 : ∀ k, (a k : ℝ) * (D.K (G k) h * D.e i (G k)) =
      ∑ l, D.e l h * ((a k : ℝ) * (D.e l (G k) * D.e i (G k))) := by
    intro k
    simp only [K, Finset.sum_mul, Finset.mul_sum]
    congr 1; funext l; ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ha]
  simp [mul_comm]

/-- An exact law reproduces the constant `1` against the kernel. -/
lemma sum_exact_K {ι : Type*} [Fintype ι] {p : ι → X} {q : ι → ℝ} (h : D.Exact p q) (g : X) :
    ∑ k, q k * D.K g (p k) = 1 := by
  have h1 : ∀ k, q k * D.K g (p k) = ∑ i, D.e i g * (q k * D.e i (p k)) := by
    intro k; simp only [K, Finset.mul_sum]; congr 1; funext i; ring
  have h' : ∀ i, ∑ k, q k * D.e i (p k) = D.xbar i := h
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h']
  exact D.dot_xbar g


/-- **Integer repair.** Suppose `K` is integer-valued, `a` is an integral signed design on the list
`G` that integrates `W²` exactly with total mass `L`, and `d` is one that integrates `W` exactly with
total mass `N ∣ L`. Then one set `S` of at most `|G| + r` points carries, for every
`M ≥ 2rZ + L - N` with `N ∣ M`, nonnegative integer weights of total `M` that integrate `W`
exactly (after division by `M`). -/
theorem integer_repair [DecidableEq X] [Nonempty X] (Kint : X → X → ℤ) (hK : ∀ g h, D.K g h = Kint g h)
    {γ : Type*} [Fintype γ] [DecidableEq γ] (G : γ → X) (a d : γ → ℤ) (L N : ℕ)
    (hL : 0 < L) (hN : 0 < N) (hNL : N ∣ L)
    (ha : ∀ i j, ∑ k, (a k : ℝ) * (D.e i (G k) * D.e j (G k)) =
      (L : ℝ) * (if i = j then 1 else 0))
    (hd : ∀ i, ∑ k, (d k : ℝ) * D.e i (G k) = (N : ℝ) * D.xbar i) :
    ∃ S : Finset X, S.card ≤ Fintype.card γ + D.r ∧
      ∀ M : ℕ, N ∣ M →
        2 * D.r * repairZ (Fintype.card γ) L N D.r (∑ k, (a k).natAbs) (∑ k, (d k).natAbs)
            + L - N ≤ M →
        ∃ c : X → ℕ, (∀ x, x ∉ S → c x = 0) ∧
          ∀ i, ∑ x, (c x : ℝ) * D.e i x = (M : ℝ) * D.xbar i := by
  classical
  have hr : 0 < D.r := D.r_pos
  set H := Fintype.card γ with hH
  set A := ∑ k, (a k).natAbs with hA
  set Ad := ∑ k, (d k).natAbs with hAd
  set B := repairB D.r with hB
  set Dq := L / N with hDq
  set Z := repairZ H L N D.r A Ad with hZ
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hNL' : N ≤ L := Nat.le_of_dvd hL hNL
  have hDq1 : 1 ≤ Dq := (Nat.one_le_div_iff hN).mpr hNL'
  -- the reserve list is nonempty
  have hγ : Nonempty γ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 := ha ⟨0, hr⟩ ⟨0, hr⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, ite_true, mul_one] at h0
    exact hLR h0.symm
  have hHpos : 0 < H := Fintype.card_pos
  -- reserve weights
  let wN : γ → ℕ := fun k => L + (a k).natAbs * B + (Dq - 1) * (d k).natAbs
  have hwN_sum : ∑ k, wN k = Z := by
    simp only [wN, hZ, repairZ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hH, hA, hAd, hB, hDq]
  have hwN_pos : ∀ k, 0 < wN k := fun k => by simp only [wN]; omega
  have hZpos : 0 < Z := by
    rw [← hwN_sum]
    obtain ⟨k0⟩ := hγ
    exact lt_of_lt_of_le (hwN_pos k0) (Finset.single_le_sum (fun k _ => Nat.zero_le _)
      (Finset.mem_univ k0))
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZpos
  let ρ : γ → ℝ := fun k => (wN k : ℝ) / Z
  have hρ : ∀ k, 0 < ρ k := fun k => div_pos (by exact_mod_cast hwN_pos k) hZR
  have hρ1 : ∑ k, ρ k = 1 := by
    simp only [ρ, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hZR.ne']
    exact_mod_cast hwN_sum
  obtain ⟨ν, w, hw, hex⟩ := D.exists_reserve_law G ρ hρ hρ1
  set p : Fin D.r ⊕ γ → X := Sum.elim ν G with hp
  set q : Fin D.r ⊕ γ → ℝ := Sum.elim w (fun k => ρ k / (2 * D.r)) with hq
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · calc (Finset.univ.image p).card ≤ (Finset.univ : Finset (Fin D.r ⊕ γ)).card :=
          Finset.card_image_le
      _ = H + D.r := by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; ring
  intro M hNM hM
  -- arithmetic of the cardinality
  set m0 := M / L with hm0
  set R := M % L with hR
  have hMdec : L * m0 + R = M := Nat.div_add_mod M L
  have hNR : N ∣ R := (Nat.dvd_mod_iff hNL).mpr hNM
  set j := R / N with hj
  have hRj : R = N * j := (Nat.mul_div_cancel' hNR).symm
  have hRlt : R < L := Nat.mod_lt M hL
  have hLdq : L = N * Dq := (Nat.mul_div_cancel' hNL).symm
  have hjlt : j < Dq := by
    by_contra hcon
    push Not at hcon
    have : N * Dq ≤ N * j := Nat.mul_le_mul_left N hcon
    omega
  have hjle : j ≤ Dq - 1 := by omega
  have hRN : R + N ≤ L := by
    have : N * (j + 1) ≤ N * Dq := Nat.mul_le_mul_left N hjlt
    nlinarith
  have hP : 2 * D.r * Z ≤ L * m0 := by omega
  -- rounding
  let v : Fin D.r ⊕ γ → ℝ := fun idx => ((L * m0 : ℕ) : ℝ) * q idx / L
  obtain ⟨b, hb1, -, hb3⟩ := D.exists_rounding p v
  -- the correction
  let κ : γ → ℤ := fun k => (m0 : ℤ) - ∑ idx, b idx * Kint (G k) (p idx)
  have hq_exact : D.Exact p q := hex
  have hκR : ∀ k, (κ k : ℝ) = ∑ idx, (v idx - b idx) * D.K (G k) (p idx) := by
    intro k
    have h1 : ∑ idx, v idx * D.K (G k) (p idx) = m0 := by
      have := D.sum_exact_K hq_exact (G k)
      calc ∑ idx, v idx * D.K (G k) (p idx)
          = ((L * m0 : ℕ) : ℝ) / L * ∑ idx, q idx * D.K (G k) (p idx) := by
            rw [Finset.mul_sum]; congr 1; funext idx; simp only [v]; ring
        _ = m0 := by rw [this, mul_one]; push_cast; field_simp
    simp only [κ, sub_mul, Finset.sum_sub_distrib, h1]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    rw [hK]
  have hκB : ∀ k, |(κ k : ℝ)| ≤ B := by
    intro k
    have hsq : (κ k : ℝ) ^ 2 ≤ (D.r : ℝ) ^ 3 / 4 := by rw [hκR]; exact hb3 (G k)
    have hnat : (κ k).natAbs * (κ k).natAbs ≤ D.r ^ 3 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h2 : (((κ k).natAbs * (κ k).natAbs * 4 : ℕ) : ℝ) ≤ ((D.r ^ 3 : ℕ) : ℝ) := by
        push_cast
        have : ((κ k).natAbs : ℝ) = |(κ k : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs]
        rw [this]
        nlinarith [sq_abs (κ k : ℝ)]
      exact_mod_cast h2
    have hle : (κ k).natAbs ≤ B := Nat.le_sqrt.mpr hnat
    have : |(κ k : ℝ)| = ((κ k).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]; exact_mod_cast hle
  -- integer counts on indices
  let cI : Fin D.r ⊕ γ → ℤ := Sum.elim (fun l => (L : ℤ) * b (Sum.inl l))
    (fun k => (L : ℤ) * b (Sum.inr k) + a k * κ k + (j : ℤ) * d k)
  have hv_nonneg : ∀ idx, 0 ≤ v idx := by
    intro idx
    have hqn : 0 ≤ q idx := by
      rcases idx with l | k
      · exact hw l
      · exact div_nonneg (hρ k).le (by positivity)
    exact div_nonneg (mul_nonneg (by positivity) hqn) (by positivity)
  have hcI_nonneg : ∀ idx, 0 ≤ cI idx := by
    intro idx
    rcases idx with l | k
    · have hb0 : 0 ≤ b (Sum.inl l) :=
        le_trans (Int.floor_nonneg.mpr (hv_nonneg _)) (hb1 _).1
      simp only [cI, Sum.elim_inl]
      positivity
    · have hreal : (0 : ℝ) ≤ (cI (Sum.inr k) : ℝ) := by
        simp only [cI, Sum.elim_inr]
        push_cast
        have hbv : v (Sum.inr k) - 1 ≤ (b (Sum.inr k) : ℝ) := by
          have h1 := (hb1 (Sum.inr k)).1
          have h2 := Int.sub_one_lt_floor (v (Sum.inr k))
          have h3 : ((⌊v (Sum.inr k)⌋ : ℤ) : ℝ) ≤ (b (Sum.inr k) : ℝ) := by exact_mod_cast h1
          linarith
        have hvk : v (Sum.inr k) = ((L * m0 : ℕ) : ℝ) * ((wN k : ℝ) / Z / (2 * D.r)) / L := rfl
        have hak : -((a k).natAbs * (B : ℝ)) ≤ (a k : ℝ) * κ k := by
          have := abs_mul (a k : ℝ) (κ k : ℝ)
          have h4 : |(a k : ℝ)| * |(κ k : ℝ)| ≤ |(a k : ℝ)| * B :=
            mul_le_mul_of_nonneg_left (hκB k) (abs_nonneg _)
          have h5 : ((a k).natAbs : ℝ) = |(a k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
          rw [h5]
          nlinarith [neg_abs_le ((a k : ℝ) * κ k)]
        have hdk : -(((Dq - 1 : ℕ) : ℝ) * (d k).natAbs) ≤ (j : ℝ) * d k := by
          have h5 : ((d k).natAbs : ℝ) = |(d k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
          have hj' : (j : ℝ) ≤ ((Dq - 1 : ℕ) : ℝ) := by exact_mod_cast hjle
          rw [h5]
          nlinarith [neg_abs_le (d k : ℝ), abs_nonneg (d k : ℝ), (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        have hwk : (wN k : ℝ) = L + (a k).natAbs * B + ((Dq - 1 : ℕ) : ℝ) * (d k).natAbs := by
          simp only [wN]; push_cast; ring
        have hPZ : (2 * D.r * Z : ℝ) ≤ (L * m0 : ℕ) := by exact_mod_cast hP
        -- L * b ≥ P * wN/(2 r Z) - L ≥ wN - L
        have hmain : (wN k : ℝ) - L ≤ (L : ℝ) * b (Sum.inr k) := by
          have hLv : (L : ℝ) * (v (Sum.inr k) - 1) ≤ (L : ℝ) * b (Sum.inr k) :=
            mul_le_mul_of_nonneg_left hbv (by positivity)
          have hLv2 : (L : ℝ) * v (Sum.inr k) = ((L * m0 : ℕ) : ℝ) * (wN k : ℝ) / (2 * D.r * Z) := by
            rw [hvk]; field_simp
          have hge : (wN k : ℝ) ≤ ((L * m0 : ℕ) : ℝ) * (wN k : ℝ) / (2 * D.r * Z) := by
            rw [le_div_iff₀ (by positivity)]
            have hw0 : (0 : ℝ) ≤ wN k := by positivity
            nlinarith
          nlinarith
        nlinarith
      exact_mod_cast hreal
  -- exactness of the corrected counts
  have hexI : ∀ i, ∑ idx, (cI idx : ℝ) * D.e i (p idx) = (M : ℝ) * D.xbar i := by
    intro i
    have hsa := D.sum_signed_e G a L ha i
    have hsK : ∀ h, ∑ k, (a k : ℝ) * (D.K (G k) h * D.e i (G k)) = (L : ℝ) * D.e i h :=
      fun h => D.sum_signed_K_e G a L ha h i
    have hsplit : ∑ idx, (cI idx : ℝ) * D.e i (p idx) =
        (L : ℝ) * ∑ idx, (b idx : ℝ) * D.e i (p idx) +
          ∑ k, (a k : ℝ) * κ k * D.e i (G k) + (j : ℝ) * ∑ k, (d k : ℝ) * D.e i (G k) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
      simp only [cI, hp, Sum.elim_inl, Sum.elim_inr]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      have e1 : ∀ x : Fin D.r, (L : ℝ) * (b (Sum.inl x) : ℝ) * D.e i (ν x) =
          (L : ℝ) * ((b (Sum.inl x) : ℝ) * D.e i (ν x)) := fun x => by ring
      have e2 : ∀ x : γ, (L : ℝ) * (b (Sum.inr x) : ℝ) * D.e i (G x) =
          (L : ℝ) * ((b (Sum.inr x) : ℝ) * D.e i (G x)) := fun x => by ring
      have e3 : ∀ x : γ, (j : ℝ) * (d x : ℝ) * D.e i (G x) =
          (j : ℝ) * ((d x : ℝ) * D.e i (G x)) := fun x => by ring
      simp only [e1, e2, e3]
      ring
    have hκsum : ∑ k, (a k : ℝ) * κ k * D.e i (G k) =
        (m0 : ℝ) * ((L : ℝ) * D.xbar i) - (L : ℝ) * ∑ idx, (b idx : ℝ) * D.e i (p idx) := by
      have : ∀ k, (a k : ℝ) * κ k * D.e i (G k) =
          (m0 : ℝ) * ((a k : ℝ) * D.e i (G k)) -
            ∑ idx, (b idx : ℝ) * ((a k : ℝ) * (D.K (G k) (p idx) * D.e i (G k))) := by
        intro k
        have hb : ∑ idx, (b idx : ℝ) * ((a k : ℝ) * (D.K (G k) (p idx) * D.e i (G k))) =
            (a k : ℝ) * (∑ idx, (b idx : ℝ) * (Kint (G k) (p idx) : ℝ)) * D.e i (G k) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun idx _ => ?_)
          rw [hK]; ring
        rw [hb]
        simp only [κ]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_sub_distrib, ← Finset.mul_sum, hsa,
        Finset.sum_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun idx _ => ?_)
      rw [← Finset.mul_sum, hsK]; ring
    rw [hsplit, hκsum, hd i]
    have hMR : (M : ℝ) = (L : ℝ) * m0 + N * j := by
      have : ((L * m0 + N * j : ℕ) : ℝ) = M := by rw [← hRj, hMdec]
      rw [← this]; push_cast; ring
    rw [hMR]; ring
  -- merge indices with equal points
  refine ⟨fun x => ∑ idx ∈ Finset.univ.filter (fun idx => p idx = x), (cI idx).toNat, ?_, ?_⟩
  · intro x hx
    apply Finset.sum_eq_zero
    intro idx hidx
    exfalso
    apply hx
    rw [Finset.mem_filter] at hidx
    exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx.2⟩
  · intro i
    rw [← hexI i]
    have hcast : ∀ idx, (((cI idx).toNat : ℕ) : ℝ) = (cI idx : ℝ) := by
      intro idx
      have : (((cI idx).toNat : ℕ) : ℤ) = cI idx := Int.toNat_of_nonneg (hcI_nonneg idx)
      exact_mod_cast this
    simp only [Nat.cast_sum, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ p (fun idx => (cI idx : ℝ) * D.e i (p idx))]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun idx hidx => ?_))
    rw [Finset.mem_filter] at hidx
    rw [hcast, hidx.2]

end KData

end TWisePerm
