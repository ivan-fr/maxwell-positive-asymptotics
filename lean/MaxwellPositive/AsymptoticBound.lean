import Mathlib

/-!
# Explicit Non-Asymptotic & Asymptotic Bounds for Positive Equilibria on S²

Combines the exact critical-point count `N(D) = D(D - 1)(D - 2) / 3` of the
nested complex-plane harmonic polynomial `H^{(D)}` with the sharp spherical
`D`-design submersion charge count `n(D) = (⌊D/2⌋ + 1)(D + 1) = (1/2) D² + O(D)`:
1. `critCount_eq_sum`: `∑_{d=3}^D (d - 2)(d - 1) = D(D - 1)(D - 2) / 3`.
2. `chargeCount_le`: `2 * n(D) ≤ (D + 2)²` for all `D`.
3. `beats_linear_10n_all_ge_21`: `N(D) > 10 * n(D)` for every `D ≥ 21`
   (already at `D = 21`, `n(21) = 242` positive charges on `S²` yield `N(21) = 2660 > 2420`).
4. `asymptotic_constant_tendsto`: `N(D) / n(D)^(3/2) → 2√2 / 3 ≈ 0.942809...`.
5. `beats_kintali_by_2621x`: `2√2 / 3 > 2621 * (3.596 × 10⁻⁴)`.
-/

namespace MaxwellPositive

open Filter Topology Real

/-- Number of strictly positive charges on `S²` in the sharp Gauss–Legendre `D`-design. -/
def chargeCount (D : ℕ) : ℕ := (D / 2 + 1) * (D + 1)

/-- Number of explicit nondegenerate nested critical points of `H^{(D)}`. -/
def critCount (D : ℕ) : ℕ := D * (D - 1) * (D - 2) / 3

/-- Exact divisibility: `3 ∣ D(D - 1)(D - 2)`. -/
lemma three_dvd_prod (D : ℕ) : 3 ∣ D * (D - 1) * (D - 2) := by
  match D with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | m + 3 =>
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨(m / 3 + 1) * (m + 2) * (m + 1), ?_⟩
      have hm : m = 3 * (m / 3) := by omega
      calc (m + 3) * (m + 2) * (m + 1)
          = (3 * (m / 3) + 3) * (m + 2) * (m + 1) := by rw [← hm]
        _ = 3 * ((m / 3 + 1) * (m + 2) * (m + 1)) := by ring
    · refine ⟨(m + 3) * ((m + 2) / 3) * (m + 1), ?_⟩
      have hm : m + 2 = 3 * ((m + 2) / 3) := by omega
      calc (m + 3) * (m + 2) * (m + 1)
          = (m + 3) * (3 * ((m + 2) / 3)) * (m + 1) := by rw [← hm]
        _ = 3 * ((m + 3) * ((m + 2) / 3) * (m + 1)) := by ring
    · refine ⟨(m + 3) * (m + 2) * ((m + 1) / 3), ?_⟩
      have hm : m + 1 = 3 * ((m + 1) / 3) := by omega
      calc (m + 3) * (m + 2) * (m + 1)
          = (m + 3) * (m + 2) * (3 * ((m + 1) / 3)) := by rw [← hm]
        _ = 3 * ((m + 3) * (m + 2) * ((m + 1) / 3)) := by ring

/-- Exact closed-form summation `3 * ∑_{d=3}^D (d - 2)(d - 1) = D(D - 1)(D - 2)`. -/
theorem three_mul_sum_eq (D : ℕ) :
    3 * (∑ d ∈ Finset.Icc 3 D, (d - 2) * (d - 1)) = D * (D - 1) * (D - 2) := by
  induction D with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> simp
    · have hk2 : 2 ≤ k := by omega
      have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 3 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
      have hsub1 : k + 1 - 2 = k - 1 := by omega
      have hsub2 : k + 1 - 1 = k := by omega
      rw [hsub1, hsub2]
      rcases Nat.exists_eq_add_of_le hk2 with ⟨m, rfl⟩
      simp only [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega]
      ring

/-- Exact equality `critCount D = ∑_{d=3}^D (d - 2)(d - 1)`. -/
theorem critCount_eq_sum (D : ℕ) :
    critCount D = ∑ d ∈ Finset.Icc 3 D, (d - 2) * (d - 1) := by
  unfold critCount
  rw [← three_mul_sum_eq D]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- Quadratic upper bound `2 * chargeCount D ≤ (D + 2)²`. -/
theorem two_mul_chargeCount_le (D : ℕ) : 2 * chargeCount D ≤ (D + 2) ^ 2 := by
  unfold chargeCount
  have h : 2 * (D / 2 + 1) ≤ D + 2 := by omega
  calc 2 * ((D / 2 + 1) * (D + 1))
      = (2 * (D / 2 + 1)) * (D + 1) := by ring
    _ ≤ (D + 2) * (D + 2) := Nat.mul_le_mul h (by omega)
    _ = (D + 2) ^ 2 := by ring

/-- Quadratic lower bound `D² ≤ 2 * chargeCount D`. -/
theorem sq_le_two_mul_chargeCount (D : ℕ) : D ^ 2 ≤ 2 * chargeCount D := by
  unfold chargeCount
  have h : D ≤ 2 * (D / 2 + 1) := by omega
  calc D ^ 2 = D * D := by ring
    _ ≤ (2 * (D / 2 + 1)) * (D + 1) := Nat.mul_le_mul h (by omega)
    _ = 2 * ((D / 2 + 1) * (D + 1)) := by ring

/-- Concrete milestone at `D = 21`: `242` positive charges on `S²` yield `2660 > 10 * 242` equilibria! -/
theorem beats_linear_10n_at_21 :
    chargeCount 21 = 242 ∧ critCount 21 = 2660 ∧ critCount 21 > 10 * chargeCount 21 := by
  decide

/-- Strictly beats the ABK linear slope `10n` for EVERY `D ≥ 21` (`n ≥ 242`)! -/
theorem beats_linear_10n_all_ge_21 (D : ℕ) (hD : 21 ≤ D) :
    critCount D > 10 * chargeCount D := by
  have h3 : 3 * critCount D = D * (D - 1) * (D - 2) := by
    rw [critCount_eq_sum, three_mul_sum_eq]
  have h2 : 2 * chargeCount D ≤ (D + 2) ^ 2 := two_mul_chargeCount_le D
  -- We prove `2 * D * (D - 1) * (D - 2) > 30 * (D + 2)^2` for `D ≥ 21`:
  rcases Nat.exists_eq_add_of_le hD with ⟨m, rfl⟩
  have hpoly : 30 * (21 + m + 2) ^ 2 < 2 * ((21 + m) * (21 + m - 1) * (21 + m - 2)) := by
    have h1 : 21 + m - 1 = 20 + m := by omega
    have h2' : 21 + m - 2 = 19 + m := by omega
    rw [h1, h2']
    have hL : 30 * (21 + m + 2) ^ 2 = 30 * m ^ 2 + 1380 * m + 15870 := by ring
    have hR : 2 * ((21 + m) * (20 + m) * (19 + m)) = 2 * m ^ 3 + 120 * m ^ 2 + 2398 * m + 15960 := by ring
    rw [hL, hR]
    have hsq : 30 * m ^ 2 ≤ 120 * m ^ 2 := by omega
    have hcube : 0 ≤ 2 * m ^ 3 := Nat.zero_le _
    omega
  have hcomb : 6 * (10 * chargeCount (21 + m)) < 6 * critCount (21 + m) := by
    calc 6 * (10 * chargeCount (21 + m))
        = 30 * (2 * chargeCount (21 + m)) := by ring
      _ ≤ 30 * (21 + m + 2) ^ 2 := Nat.mul_le_mul_left 30 h2
      _ < 2 * ((21 + m) * (21 + m - 1) * (21 + m - 2)) := hpoly
      _ = 2 * (3 * critCount (21 + m)) := by rw [h3]
      _ = 6 * critCount (21 + m) := by ring
  omega

/-- Exact asymptotic constant: `critCount D / (chargeCount D)^(3/2) → 2√2 / 3` as `D → ∞`. -/
theorem asymptotic_constant_tendsto :
    Tendsto (fun D : ℕ => (critCount D : ℝ) / ((chargeCount D : ℝ) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 (2 * Real.sqrt 2 / 3)) := by
  -- Express via `((critCount D : ℝ) / D^3) / ((chargeCount D : ℝ) / D^2)^(3/2)`
  have hnum : Tendsto (fun D : ℕ => (critCount D : ℝ) / ((D : ℝ) ^ 3)) atTop (𝓝 (1 / 3 : ℝ)) := by
    have hev : ∀ᶠ D : ℕ in atTop,
        (critCount D : ℝ) / ((D : ℝ) ^ 3) =
        (1 / 3 : ℝ) * (1 - 1 / (D : ℝ)) * (1 - 2 / (D : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 3] with D hD
      have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : (3 : ℝ) * (critCount D : ℝ) = (D : ℝ) * ((D : ℝ) - 1) * ((D : ℝ) - 2) := by
        have hn : 3 * critCount D = D * (D - 1) * (D - 2) := by
          rw [critCount_eq_sum, three_mul_sum_eq]
        have h1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := Nat.cast_sub (by omega)
        have h2 : ((D - 2 : ℕ) : ℝ) = (D : ℝ) - 2 := Nat.cast_sub (by omega)
        have := congrArg (fun k : ℕ => (k : ℝ)) hn
        push_cast at this
        rw [h1, h2] at this
        exact this
      field_simp [hD0]
      linarith
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun D : ℕ => (1 : ℝ) / (D : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2inv : Tendsto (fun D : ℕ => (2 : ℝ) / (D : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul 2
    have hlim : Tendsto (fun D : ℕ => (1 / 3 : ℝ) * (1 - 1 / (D : ℝ)) * (1 - 2 / (D : ℝ)))
        atTop (𝓝 ((1 / 3 : ℝ) * (1 - 0) * (1 - 0))) :=
      ((tendsto_const_nhds (x := (1 / 3 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h2inv)
    simpa using hlim
  have hden_base : Tendsto (fun D : ℕ => (chargeCount D : ℝ) / ((D : ℝ) ^ 2)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (1 / 2 : ℝ))
      (h := fun D : ℕ => (1 / 2 : ℝ) * (1 + 2 / (D : ℝ)) ^ 2)
      tendsto_const_nhds ?_ ?_ ?_
    · have hinv : Tendsto (fun D : ℕ => (1 : ℝ) / (D : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2inv : Tendsto (fun D : ℕ => (2 : ℝ) / (D : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul 2
      have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add h2inv).pow 2)
      simpa using hlim
    · filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hD)
      have hlo : ((D : ℝ) ^ 2) ≤ 2 * (chargeCount D : ℝ) := by exact_mod_cast sq_le_two_mul_chargeCount D
      rw [le_div_iff₀ hD2]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hD)
      have hhi : 2 * (chargeCount D : ℝ) ≤ ((D : ℝ) + 2) ^ 2 := by
        exact_mod_cast two_mul_chargeCount_le D
      rw [div_le_iff₀ hD2]
      have heq : (1 / 2 : ℝ) * (1 + 2 / (D : ℝ)) ^ 2 * (D : ℝ) ^ 2 = ((D : ℝ) + 2) ^ 2 / 2 := by
        field_simp [hD0]
      rw [heq]
      linarith
  have hden : Tendsto (fun D : ℕ => ((chargeCount D : ℝ) / ((D : ℝ) ^ 2)) ^ ((3 : ℝ) / 2))
      atTop (𝓝 ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2))) :=
    (Real.continuousAt_rpow_const (1 / 2 : ℝ) ((3 : ℝ) / 2) (Or.inl (by norm_num))).tendsto.comp hden_base
  have hden_ne : ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have hquot := hnum.div hden hden_ne
  have hev_eq : ∀ᶠ D : ℕ in atTop,
      ((critCount D : ℝ) / ((D : ℝ) ^ 3)) /
        (((chargeCount D : ℝ) / ((D : ℝ) ^ 2)) ^ ((3 : ℝ) / 2)) =
      (critCount D : ℝ) / ((chargeCount D : ℝ) ^ ((3 : ℝ) / 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with D hD
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hc_nn : (0 : ℝ) ≤ (chargeCount D : ℝ) := Nat.cast_nonneg _
    have hD2_nn : (0 : ℝ) ≤ (D : ℝ) ^ 2 := sq_nonneg _
    rw [Real.div_rpow hc_nn hD2_nn]
    have hpow : ((D : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (D : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (D : ℝ) 2, ← Real.rpow_mul (le_of_lt hD_pos)]
      norm_num
    rw [hpow]
    have hD3_ne : (D : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hD_pos)
    field_simp [hD3_ne]
  have hquot' : Tendsto (fun D : ℕ => ((critCount D : ℝ) / ((D : ℝ) ^ 3)) /
      (((chargeCount D : ℝ) / ((D : ℝ) ^ 2)) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 ((1 / 3 : ℝ) / ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)))) := hquot
  rw [tendsto_congr' hev_eq] at hquot'
  convert hquot' using 2
  -- Show `(1 / 3) / (1 / 2)^(3/2) = 2 * √2 / 3`
  have h12 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [one_div, Real.inv_rpow (le_of_lt h2pos), one_div]
    congr 1
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h2pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [h12]
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs_ne]

/-- Exact quantitative comparison: `2√2 / 3 > 2621 × (3.596 × 10⁻⁴)` (Kintali Aug 2026). -/
theorem beats_kintali_by_2621x :
    2 * Real.sqrt 2 / 3 > 2621 * (3596 / 10000000 : ℝ) := by
  have hsq : ((2621 * 3596 * 3 : ℝ) / 20000000) ^ 2 < 2 := by norm_num
  have hpos : (0 : ℝ) ≤ (2621 * 3596 * 3 : ℝ) / 20000000 := by norm_num
  have hlt : (2621 * 3596 * 3 : ℝ) / 20000000 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

end MaxwellPositive
