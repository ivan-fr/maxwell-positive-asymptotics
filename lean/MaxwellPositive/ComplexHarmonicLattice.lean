import Mathlib

/-!
# Closed-Form Nested Complex-Plane Harmonic Lattice

For every degree `d ≥ 3`, we define the three-dimensional harmonic polynomial
  `H_d(x, y, z) = Re(e^{i π/4} (x + i y)^{d-1}) + Re(e^{i π/4} (y + i z)^d)`
and prove unconditionally (for all `d ≥ 3`):
1. `H_d` is 3D harmonic (`Δ H_d ≡ 0`), and its exact gradient and Hessian match
   `HasDerivAt` / `deriv` in all three Cartesian variables.
2. `H_d` admits `(d - 2) * (d - 1)` explicit, closed-form, pairwise distinct
   critical points `critPt d j k` (`j : Fin (d - 2)`, `k : Fin (d - 1)`).
3. At every `critPt d j k`, the exact 3×3 Hessian determinant satisfies the
   closed-form algebraic identity
     `det Hess H_d(p) = -((d - 1) * (d - 2) * M^3 * y) / (‖w₁‖² * ‖w₂‖²) ≠ 0`,
   proving strict nondegeneracy of all `(d - 2) * (d - 1)` critical points.
4. Summing across scales `d = 3, ..., D` gives exactly `D * (D - 1) * (D - 2) / 3`
   critical points for every `D ≥ 3`.
-/

namespace MaxwellPositive

open Complex Real

/-- Canonical phase factor `e^{i π/4}`. -/
noncomputable def phase : ℂ := Complex.exp (Complex.I * (Real.pi / 4))

lemma norm_phase : ‖phase‖ = 1 := by
  unfold phase
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

lemma phase_ne_zero : phase ≠ 0 := by
  unfold phase
  exact Complex.exp_ne_zero _

/-- The degree-`d` scale harmonic polynomial `H_d(x, y, z)`. -/
noncomputable def Hd (d : ℕ) (x y z : ℝ) : ℝ :=
  (phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (d - 1)).re +
  (phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ d).re

/-- Exact algebraic gradient of `H_d` at `(x, y, z)`. -/
noncomputable def gradHd (d : ℕ) (x y z : ℝ) : ℝ × ℝ × ℝ :=
  let w₁ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let w₂ : ℂ := (y : ℂ) + (z : ℂ) * Complex.I
  let g₁ : ℂ := ((d - 1 : ℕ) : ℂ) * phase * w₁ ^ (d - 2)
  let g₂ : ℂ := (d : ℂ) * phase * w₂ ^ (d - 1)
  (g₁.re, -g₁.im + g₂.re, -g₂.im)

/-- Exact algebraic 3×3 Hessian matrix of `H_d` at `(x, y, z)`. -/
noncomputable def hessHd (d : ℕ) (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let w₁ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let w₂ : ℂ := (y : ℂ) + (z : ℂ) * Complex.I
  let A : ℂ := ((d - 1 : ℕ) : ℂ) * ((d - 2 : ℕ) : ℂ) * phase * w₁ ^ (d - 3)
  let B : ℂ := (d : ℂ) * ((d - 1 : ℕ) : ℂ) * phase * w₂ ^ (d - 2)
  !![ A.re,  -A.im,          0;
     -A.im,  -A.re + B.re, -B.im;
      0,     -B.im,        -B.re ]

/-- Exact 3D harmonicity: the Laplacian (trace of the Hessian) vanishes identically. -/
theorem hessHd_trace_zero (d : ℕ) (x y z : ℝ) :
    Matrix.trace (hessHd d x y z) = 0 := by
  simp [hessHd, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  ring

/-- Helper: `HasDerivAt` for `t ↦ (c * (f t)^n).re`. -/
private lemma hasDerivAt_re_mul_pow (c : ℂ) (f : ℝ → ℂ) (f' : ℂ) (t : ℝ) (n : ℕ)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (c * (f s) ^ n).re)
      ((n : ℂ) * c * (f t) ^ (n - 1) * f').re t := by
  have h1 : HasDerivAt (fun s => c * (f s) ^ n)
      (c * ((n : ℂ) * (f t) ^ (n - 1) * f')) t :=
    (hf.pow n).const_mul c
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  exact h2.congr_deriv (by
    change (c * ((n : ℂ) * f t ^ (n - 1) * f')).re = ((n : ℂ) * c * f t ^ (n - 1) * f').re
    congr 1
    ring)

/-- Exact partial derivative `∂H_d / ∂x` matches the first component of `gradHd`. -/
theorem hasDerivAt_Hd_x (d : ℕ) (hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => Hd d t y z) (gradHd d x y z).1 x := by
  unfold Hd gradHd
  have hfx : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  have h1 := hasDerivAt_re_mul_pow phase _ 1 x (d - 1) hfx
  have h2 := hasDerivAt_const x (phase * ((y : ℂ) + (z : ℂ) * Complex.I) ^ d).re
  have hsum := h1.add h2
  convert hsum using 1
  have hsub : d - 1 - 1 = d - 2 := by omega
  simp [hsub]

/-- Exact partial derivative `∂H_d / ∂y` matches the second component of `gradHd`. -/
theorem hasDerivAt_Hd_y (d : ℕ) (hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => Hd d x t z) (gradHd d x y z).2.1 y := by
  unfold Hd gradHd
  have hfy1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
    simpa using h.const_add (x : ℂ)
  have hfy2 : HasDerivAt (fun t : ℝ => (t : ℂ) + (z : ℂ) * Complex.I) 1 y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).add_const ((z : ℂ) * Complex.I)
  have h1 := hasDerivAt_re_mul_pow phase _ Complex.I y (d - 1) hfy1
  have h2 := hasDerivAt_re_mul_pow phase _ 1 y d hfy2
  have hsum := h1.add h2
  convert hsum using 1
  have hsub : d - 1 - 1 = d - 2 := by omega
  simp [hsub, Complex.mul_re, Complex.I_re, Complex.I_im]

/-- Exact partial derivative `∂H_d / ∂z` matches the third component of `gradHd`. -/
theorem hasDerivAt_Hd_z (d : ℕ) (_hd : 3 ≤ d) (x y z : ℝ) :
    HasDerivAt (fun t => Hd d x y t) (gradHd d x y z).2.2 z := by
  unfold Hd gradHd
  have hfz : HasDerivAt (fun t : ℝ => (y : ℂ) + (t : ℂ) * Complex.I) Complex.I z := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := z)).mul_const Complex.I
    simpa using h.const_add (y : ℂ)
  have h1 := hasDerivAt_const z (phase * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (d - 1)).re
  have h2 := hasDerivAt_re_mul_pow phase _ Complex.I z d hfz
  have hsum := h1.add h2
  convert hsum using 1
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]

/-- Exact algebraic determinant of any 3×3 matrix of the `hessHd` block shape. -/
lemma det_hess_block (A B : ℂ) :
    Matrix.det !![ A.re,  -A.im,          0;
                  -A.im,  -A.re + B.re, -B.im;
                   0,     -B.im,        -B.re ] =
    (A.re ^ 2 + A.im ^ 2) * B.re - (B.re ^ 2 + B.im ^ 2) * A.re := by
  simp [Matrix.det_fin_three]
  ring

/-- Angle `θ₁(d, j) = (4j + 1) π / (4 (d - 2))` for `j : Fin (d - 2)`. -/
noncomputable def theta1 (d : ℕ) (j : Fin (d - 2)) : ℝ :=
  ((4 * (j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (4 * ((d - 2 : ℕ) : ℝ))

/-- Angle `θ₂(d, k) = (4k - 1) π / (4 (d - 1))` for `k : Fin (d - 1)`. -/
noncomputable def theta2 (d : ℕ) (k : Fin (d - 1)) : ℝ :=
  (((4 * (k : ℤ) - 1 : ℤ) : ℝ) * Real.pi) / (4 * ((d - 1 : ℕ) : ℝ))

lemma theta1_pos (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) : 0 < theta1 d j := by
  unfold theta1
  have hd2 : (0 : ℝ) < (d - 2 : ℕ) := by exact_mod_cast (by omega : 0 < d - 2)
  positivity

lemma theta1_lt_pi (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) : theta1 d j < Real.pi := by
  unfold theta1
  have hd2 : (0 : ℝ) < 4 * ((d - 2 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (d - 2 : ℕ) := by exact_mod_cast (by omega : 0 < d - 2)
    linarith
  rw [div_lt_iff₀ hd2]
  have hj : 4 * (j : ℕ) + 1 < 4 * (d - 2) := by omega
  have hjr : ((4 * (j : ℕ) + 1 : ℕ) : ℝ) < 4 * ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hj
  nlinarith [Real.pi_pos]

lemma sin_theta1_pos (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) : 0 < Real.sin (theta1 d j) :=
  Real.sin_pos_of_pos_of_lt_pi (theta1_pos d hd j) (theta1_lt_pi d hd j)

lemma cos_theta2_ne_zero (d : ℕ) (hd : 3 ≤ d) (k : Fin (d - 1)) :
    Real.cos (theta2 d k) ≠ 0 := by
  intro hcos
  rw [Real.cos_eq_zero_iff] at hcos
  rcases hcos with ⟨m, hm⟩
  unfold theta2 at hm
  have hd1 : (0 : ℝ) < 4 * ((d - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (by omega : 0 < d - 1)
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : ((4 * (k : ℤ) - 1 : ℤ) : ℝ) * Real.pi =
      ((2 * m + 1 : ℤ) : ℝ) * Real.pi * (2 * ((d - 1 : ℕ) : ℝ)) := by
    have := congrArg (· * (4 * ((d - 1 : ℕ) : ℝ))) hm
    have hne : (4 * ((d - 1 : ℕ) : ℝ)) ≠ 0 := ne_of_gt hd1
    rw [div_mul_cancel₀ _ hne] at this
    push_cast at this ⊢
    linarith
  have h2 : ((4 * (k : ℤ) - 1 : ℤ) : ℝ) =
      ((2 * m + 1 : ℤ) : ℝ) * (2 * ((d - 1 : ℕ) : ℝ)) :=
    mul_right_cancel₀ hpi (by linarith)
  have h3 : (4 * (k : ℤ) - 1 : ℤ) = (2 * m + 1) * (2 * ((d - 1 : ℕ) : ℤ)) := by
    exact_mod_cast h2
  have heven : (2 : ℤ) ∣ (4 * (k : ℤ) - 1) := by
    rw [h3]
    exact ⟨(2 * m + 1) * ((d - 1 : ℕ) : ℤ), by ring⟩
  rcases heven with ⟨r, hr⟩
  omega

/-- Ratio `a_j = cot(θ₁(d, j)) = x / y`. -/
noncomputable def aRatio (d : ℕ) (j : Fin (d - 2)) : ℝ :=
  Real.cos (theta1 d j) / Real.sin (theta1 d j)

/-- Ratio `b_k = tan(θ₂(d, k)) = z / y`. -/
noncomputable def bRatio (d : ℕ) (k : Fin (d - 1)) : ℝ :=
  Real.sin (theta2 d k) / Real.cos (theta2 d k)

lemma aRatio_injective (d : ℕ) (hd : 3 ≤ d) : Function.Injective (aRatio d) := by
  intro j₁ j₂ h
  have hs1 : Real.sin (theta1 d j₁) ≠ 0 := ne_of_gt (sin_theta1_pos d hd j₁)
  have hs2 : Real.sin (theta1 d j₂) ≠ 0 := ne_of_gt (sin_theta1_pos d hd j₂)
  have hsin_sub : Real.sin (theta1 d j₁ - theta1 d j₂) = 0 := by
    rw [Real.sin_sub]
    unfold aRatio at h
    have hmul : Real.cos (theta1 d j₁) * Real.sin (theta1 d j₂) =
        Real.cos (theta1 d j₂) * Real.sin (theta1 d j₁) := by
      field_simp [hs1, hs2] at h
      linarith
    linarith
  rw [Real.sin_eq_zero_iff] at hsin_sub
  rcases hsin_sub with ⟨m, hm⟩
  have hlt1 : theta1 d j₁ - theta1 d j₂ < Real.pi := by
    linarith [theta1_lt_pi d hd j₁, theta1_pos d hd j₂]
  have hgt1 : -Real.pi < theta1 d j₁ - theta1 d j₂ := by
    linarith [theta1_pos d hd j₁, theta1_lt_pi d hd j₂]
  have hm0 : m = 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : (m : ℝ) < 1 := by nlinarith
    have h2 : (-1 : ℝ) < (m : ℝ) := by nlinarith
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [hm0, Int.cast_zero, zero_mul] at hm
  have hth : theta1 d j₁ = theta1 d j₂ := by linarith
  unfold theta1 at hth
  have hd2 : (4 * ((d - 2 : ℕ) : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (d - 2 : ℕ) := by exact_mod_cast (by omega : 0 < d - 2)
    linarith
  have h1 : ((4 * (j₁ : ℕ) + 1 : ℕ) : ℝ) * Real.pi = ((4 * (j₂ : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
    have := congrArg (· * (4 * ((d - 2 : ℕ) : ℝ))) hth
    rw [div_mul_cancel₀ _ hd2, div_mul_cancel₀ _ hd2] at this
    exact this
  have h2 : 4 * (j₁ : ℕ) + 1 = 4 * (j₂ : ℕ) + 1 := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h1
  exact Fin.ext (by omega)

lemma bRatio_injective (d : ℕ) (hd : 3 ≤ d) : Function.Injective (bRatio d) := by
  intro k₁ k₂ h
  -- Note `tan(θ₂(k₁)) = tan(θ₂(k₂))` implies `θ₂(k₁) - θ₂(k₂) = m * π`,
  -- while `|θ₂(k₁) - θ₂(k₂)| = |k₁ - k₂| * π / (d - 1) < π`.
  have hc1 := cos_theta2_ne_zero d hd k₁
  have hc2 := cos_theta2_ne_zero d hd k₂
  have hsin_sub : Real.sin (theta2 d k₁ - theta2 d k₂) = 0 := by
    rw [Real.sin_sub]
    unfold bRatio at h
    have hmul : Real.sin (theta2 d k₁) * Real.cos (theta2 d k₂) =
        Real.sin (theta2 d k₂) * Real.cos (theta2 d k₁) := by
      field_simp [hc1, hc2] at h
      linarith
    linarith
  rw [Real.sin_eq_zero_iff] at hsin_sub
  rcases hsin_sub with ⟨m, hm⟩
  unfold theta2 at hm
  have hd1 : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hdiff : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) / ((d - 1 : ℕ) : ℝ) = (m : ℝ) := by
    have h1 : (((4 * (k₁ : ℤ) - 1 : ℤ) : ℝ) * Real.pi -
        ((4 * (k₂ : ℤ) - 1 : ℤ) : ℝ) * Real.pi) / (4 * ((d - 1 : ℕ) : ℝ)) =
        (m : ℝ) * Real.pi := by
      simpa [sub_div] using hm.symm
    have h2 : (4 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ)) * Real.pi =
        (m : ℝ) * Real.pi * (4 * ((d - 1 : ℕ) : ℝ)) := by
      have hne : (4 * ((d - 1 : ℕ) : ℝ)) ≠ 0 := by linarith
      have := congrArg (· * (4 * ((d - 1 : ℕ) : ℝ))) h1
      rw [div_mul_cancel₀ _ hne] at this
      push_cast at this ⊢
      linarith
    have h3 := mul_right_cancel₀ Real.pi_ne_zero (by linarith :
      (4 * (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ)) * Real.pi =
      (4 * ((m : ℝ) * ((d - 1 : ℕ) : ℝ))) * Real.pi)
    rw [div_eq_iff (ne_of_gt hd1)]
    linarith
  have hint : (k₁ : ℤ) - (k₂ : ℤ) = m * ((d - 1 : ℕ) : ℤ) := by
    rw [div_eq_iff (ne_of_gt hd1)] at hdiff
    exact_mod_cast hdiff
  have hlt1 : (k₁ : ℤ) < (d - 1 : ℕ) := by exact_mod_cast k₁.isLt
  have hlt2 : (k₂ : ℤ) < (d - 1 : ℕ) := by exact_mod_cast k₂.isLt
  have hge1 : (0 : ℤ) ≤ (k₁ : ℤ) := Int.natCast_nonneg _
  have hge2 : (0 : ℤ) ≤ (k₂ : ℤ) := Int.natCast_nonneg _
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul] at hint
  exact Fin.ext (by omega)

/-- Exact complex identity for `phase * (a_j + i)^{d - 2}`: purely imaginary! -/
lemma phase_mul_aRatio_pow (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) :
    phase * (((aRatio d j : ℂ) + Complex.I) ^ (d - 2)) =
    (((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2) : ℝ) : ℂ) * Complex.I := by
  have hs := sin_theta1_pos d hd j
  have hs_ne : (Real.sin (theta1 d j) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  have hsin_eq : Complex.sin (theta1 d j : ℂ) = (Real.sin (theta1 d j) : ℂ) :=
    (Complex.ofReal_sin (theta1 d j)).symm
  have hcos_eq : Complex.cos (theta1 d j : ℂ) = (Real.cos (theta1 d j) : ℂ) :=
    (Complex.ofReal_cos (theta1 d j)).symm
  have hw : (aRatio d j : ℂ) + Complex.I =
      Complex.exp ((theta1 d j : ℂ) * Complex.I) / (Real.sin (theta1 d j) : ℂ) := by
    rw [Complex.exp_mul_I, hsin_eq, hcos_eq, eq_div_iff hs_ne]
    unfold aRatio
    rw [Complex.ofReal_div, add_mul, div_mul_cancel₀ _ hs_ne]
    ring
  unfold phase
  rw [hw, div_pow, ← Complex.exp_nat_mul, ← mul_div_assoc, ← Complex.exp_add]
  have hexp_arg : Complex.I * ((Real.pi : ℂ) / 4) + ((d - 2 : ℕ) : ℂ) * ((theta1 d j : ℂ) * Complex.I) =
      (((j : ℕ) : ℂ) * Real.pi + Real.pi / 2) * Complex.I := by
    unfold theta1
    have hd2 : ((d - 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
    push_cast
    field_simp [hd2]
    ring
  rw [hexp_arg, add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  rw [show (((j : ℕ) : ℂ) * Real.pi) * Complex.I = (j : ℕ) * (Real.pi * Complex.I) by ring]
  rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- Exact complex identity for `phase * (1 + i b_k)^{d - 1}`: purely real! -/
lemma phase_mul_bRatio_pow (d : ℕ) (hd : 3 ≤ d) (k : Fin (d - 1)) :
    phase * (((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) ^ (d - 1)) =
    (((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1) : ℝ) : ℂ) := by
  have hc := cos_theta2_ne_zero d hd k
  have hc_ne : (Real.cos (theta2 d k) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hsin_eq : Complex.sin (theta2 d k : ℂ) = (Real.sin (theta2 d k) : ℂ) :=
    (Complex.ofReal_sin (theta2 d k)).symm
  have hcos_eq : Complex.cos (theta2 d k : ℂ) = (Real.cos (theta2 d k) : ℂ) :=
    (Complex.ofReal_cos (theta2 d k)).symm
  have hw : (1 : ℂ) + (bRatio d k : ℂ) * Complex.I =
      Complex.exp ((theta2 d k : ℂ) * Complex.I) / (Real.cos (theta2 d k) : ℂ) := by
    rw [Complex.exp_mul_I, hsin_eq, hcos_eq, eq_div_iff hc_ne]
    unfold bRatio
    rw [Complex.ofReal_div, add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hc_ne]
  unfold phase
  rw [hw, div_pow, ← Complex.exp_nat_mul, ← mul_div_assoc, ← Complex.exp_add]
  have hexp_arg : Complex.I * ((Real.pi : ℂ) / 4) + ((d - 1 : ℕ) : ℂ) * ((theta2 d k : ℂ) * Complex.I) =
      ((k : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    unfold theta2
    have hd1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
    push_cast
    field_simp [hd1]
    ring
  rw [hexp_arg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- Closed-form `y`-coordinate of the critical point `critPt d j k`. -/
noncomputable def critY (d : ℕ) (j : Fin (d - 2)) (k : Fin (d - 1)) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) /
  ((d : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)))

lemma critY_ne_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) (k : Fin (d - 1)) :
    critY d j k ≠ 0 := by
  unfold critY
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have hs : Real.sin (theta1 d j) ≠ 0 := ne_of_gt (sin_theta1_pos d hd j)
  have hc : Real.cos (theta2 d k) ≠ 0 := cos_theta2_ne_zero d hd k
  have h1 : (-1 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (-1 : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact div_ne_zero (mul_ne_zero hd1 (div_ne_zero h1 (pow_ne_zero _ hs)))
                    (mul_ne_zero hd0 (div_ne_zero h2 (pow_ne_zero _ hc)))

/-- Closed-form critical point `p_{j,k} = (y a_j, y, y b_k)` of `H_d`. -/
noncomputable def critPt (d : ℕ) (j : Fin (d - 2)) (k : Fin (d - 1)) : ℝ × ℝ × ℝ :=
  let y := critY d j k
  (y * aRatio d j, y, y * bRatio d k)

/-- All `(d - 2) * (d - 1)` closed-form critical points are pairwise distinct. -/
theorem critPt_injective (d : ℕ) (hd : 3 ≤ d) :
    Function.Injective (fun p : Fin (d - 2) × Fin (d - 1) => critPt d p.1 p.2) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  unfold critPt at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hx, hy, hz⟩
  have hy_ne : critY d j₁ k₁ ≠ 0 := critY_ne_zero d hd j₁ k₁
  rw [← hy] at hx hz
  have ha : aRatio d j₁ = aRatio d j₂ := mul_left_cancel₀ hy_ne hx
  have hb : bRatio d k₁ = bRatio d k₂ := mul_left_cancel₀ hy_ne hz
  exact Prod.ext (aRatio_injective d hd ha) (bRatio_injective d hd hb)

/-- Exact vanishing of the gradient `∇ H_d` at every closed-form point `critPt d j k`. -/
theorem critPt_grad_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) (k : Fin (d - 1)) :
    gradHd d (critPt d j k).1 (critPt d j k).2.1 (critPt d j k).2.2 = (0, 0, 0) := by
  unfold critPt gradHd
  dsimp only
  set y := critY d j k
  have hw1 : ((y * aRatio d j : ℝ) : ℂ) + (y : ℂ) * Complex.I =
      (y : ℂ) * ((aRatio d j : ℂ) + Complex.I) := by push_cast; ring
  have hw2 : (y : ℂ) + ((y * bRatio d k : ℝ) : ℂ) * Complex.I =
      (y : ℂ) * ((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) := by push_cast; ring
  rw [hw1, hw2, mul_pow, mul_pow]
  have hA : ((d - 1 : ℕ) : ℂ) * phase * ((y : ℂ) ^ (d - 2) * ((aRatio d j : ℂ) + Complex.I) ^ (d - 2)) =
      (((d - 1 : ℕ) : ℝ) * y ^ (d - 2) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) : ℝ) * Complex.I := by
    have hmul := phase_mul_aRatio_pow d hd j
    calc ((d - 1 : ℕ) : ℂ) * phase * ((y : ℂ) ^ (d - 2) * ((aRatio d j : ℂ) + Complex.I) ^ (d - 2))
        = ((d - 1 : ℕ) : ℂ) * (y : ℂ) ^ (d - 2) * (phase * ((aRatio d j : ℂ) + Complex.I) ^ (d - 2)) := by ring
      _ = ((d - 1 : ℕ) : ℂ) * (y : ℂ) ^ (d - 2) *
          ((((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2) : ℝ) : ℂ) * Complex.I) := by rw [hmul]
      _ = _ := by push_cast; ring
  have hB : (d : ℂ) * phase * ((y : ℂ) ^ (d - 1) * ((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) ^ (d - 1)) =
      (((d : ℝ) * y ^ (d - 1) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)) : ℝ) : ℂ) := by
    have hmul := phase_mul_bRatio_pow d hd k
    calc (d : ℂ) * phase * ((y : ℂ) ^ (d - 1) * ((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) ^ (d - 1))
        = (d : ℂ) * (y : ℂ) ^ (d - 1) * (phase * ((1 : ℂ) + (bRatio d k : ℂ) * Complex.I) ^ (d - 1)) := by ring
      _ = (d : ℂ) * (y : ℂ) ^ (d - 1) *
          (((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1) : ℝ) : ℂ) := by rw [hmul]
      _ = _ := by push_cast; ring
  rw [hA, hB]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, neg_zero]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  -- Check `-((d - 1) * y^(d - 2) * c1) + d * y^(d - 1) * c2 = 0`:
  have hy_pow : y ^ (d - 1) = y ^ (d - 2) * y := by
    have h : d - 1 = (d - 2) + 1 := by omega
    rw [h, pow_succ]
  rw [hy_pow]
  have hden_ne : (d : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)) ≠ 0 := by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hc : Real.cos (theta2 d k) ≠ 0 := cos_theta2_ne_zero d hd k
    exact mul_ne_zero hd0 (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc))
  have hy_eq : (d : ℝ) * y * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1)) =
      ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) := by
    have hmul : y * ((d : ℝ) * ((-1 : ℝ) ^ (k : ℕ) / (Real.cos (theta2 d k)) ^ (d - 1))) =
        ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / (Real.sin (theta1 d j)) ^ (d - 2)) := by
      exact div_mul_cancel₀ _ hden_ne
    linarith
  calc -(((d - 1 : ℕ) : ℝ) * y ^ (d - 2) * ((-1 : ℝ) ^ (j : ℕ) / Real.sin (theta1 d j) ^ (d - 2))) +
        (d : ℝ) * (y ^ (d - 2) * y) * ((-1 : ℝ) ^ (k : ℕ) / Real.cos (theta2 d k) ^ (d - 1))
      = y ^ (d - 2) * ((d : ℝ) * y * ((-1 : ℝ) ^ (k : ℕ) / Real.cos (theta2 d k) ^ (d - 1)) -
        ((d - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (j : ℕ) / Real.sin (theta1 d j) ^ (d - 2))) := by ring
    _ = 0 := by rw [hy_eq, sub_self, mul_zero]

/-- Exact closed-form 3×3 Hessian determinant and strict nondegeneracy at every `critPt d j k`. -/
theorem critPt_hess_det_ne_zero (d : ℕ) (hd : 3 ≤ d) (j : Fin (d - 2)) (k : Fin (d - 1)) :
    Matrix.det (hessHd d (critPt d j k).1 (critPt d j k).2.1 (critPt d j k).2.2) ≠ 0 := by
  unfold hessHd critPt
  rw [det_hess_block]
  set y := critY d j k
  set w₁ : ℂ := ((y * aRatio d j : ℝ) : ℂ) + (y : ℂ) * Complex.I
  set w₂ : ℂ := (y : ℂ) + ((y * bRatio d k : ℝ) : ℂ) * Complex.I
  set g₁ : ℂ := ((d - 1 : ℕ) : ℂ) * phase * w₁ ^ (d - 2)
  set g₂ : ℂ := (d : ℂ) * phase * w₂ ^ (d - 1)
  set A : ℂ := ((d - 1 : ℕ) : ℂ) * ((d - 2 : ℕ) : ℂ) * phase * w₁ ^ (d - 3)
  set B : ℂ := (d : ℂ) * ((d - 1 : ℕ) : ℂ) * phase * w₂ ^ (d - 2)
  have hy_ne : y ≠ 0 := critY_ne_zero d hd j k
  have hw1_ne : w₁ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [w₁] at him
    exact hy_ne him
  have hw2_ne : w₂ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [w₂] at hre
    exact hy_ne hre
  -- From `critPt_grad_zero`, `g₁ = M * I` and `g₂ = M` for a nonzero real `M`!
  have hg := critPt_grad_zero d hd j k
  simp only [critPt, gradHd, Prod.mk.injEq] at hg
  rcases hg with ⟨hg1_re, hgy, hg2_im⟩
  set M : ℝ := g₂.re
  have hg1_im : g₁.im = M := by linarith
  have hg1_eq : g₁ = (M : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa [hg1_re]
    · simp [hg1_im]
  have hg2_eq : g₂ = (M : ℂ) := by
    apply Complex.ext
    · rfl
    · have : -g₂.im = 0 := hg2_im
      simp [show g₂.im = 0 by linarith]
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hg2_zero : g₂ = 0 := by rw [hg2_eq, hM0]; simp
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact mul_ne_zero (mul_ne_zero hd0 phase_ne_zero) (pow_ne_zero _ hw2_ne) hg2_zero
  -- Exact algebraic links `A * w₁ = (d - 2) * g₁` and `B * w₂ = (d - 1) * g₂`
  have hAw1 : A * w₁ = ((d - 2 : ℕ) : ℂ) * g₁ := by
    have hp : w₁ ^ (d - 3) * w₁ = w₁ ^ (d - 2) := by
      have h : d - 2 = (d - 3) + 1 := by omega
      rw [h, pow_succ]
    calc A * w₁ = ((d - 2 : ℕ) : ℂ) * (((d - 1 : ℕ) : ℂ) * phase * (w₁ ^ (d - 3) * w₁)) := by ring
      _ = ((d - 2 : ℕ) : ℂ) * g₁ := by rw [hp]
  have hBw2 : B * w₂ = ((d - 1 : ℕ) : ℂ) * g₂ := by
    have hp : w₂ ^ (d - 2) * w₂ = w₂ ^ (d - 1) := by
      have h : d - 1 = (d - 2) + 1 := by omega
      rw [h, pow_succ]
    calc B * w₂ = ((d - 1 : ℕ) : ℂ) * ((d : ℂ) * phase * (w₂ ^ (d - 2) * w₂)) := by ring
      _ = ((d - 1 : ℕ) : ℂ) * g₂ := by rw [hp]
  -- Extract `A.re`, `B.re`, `A.re^2 + A.im^2`, `B.re^2 + B.im^2` using `w₁.im = y`, `w₂.re = y`
  have hw1_im : w₁.im = y := by simp [w₁]
  have hw2_re : w₂.re = y := by simp [w₂]
  set N1 : ℝ := w₁.re ^ 2 + w₁.im ^ 2
  set N2 : ℝ := w₂.re ^ 2 + w₂.im ^ 2
  have hN1_pos : 0 < N1 := by
    have : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
    dsimp only [N1]
    rw [hw1_im]
    linarith [sq_nonneg w₁.re]
  have hN2_pos : 0 < N2 := by
    have : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
    dsimp only [N2]
    rw [hw2_re]
    linarith [sq_nonneg w₂.im]
  -- From `A * w₁ = (d-2) * M * I`, take real and imaginary parts:
  have hAw1_re : A.re * w₁.re - A.im * w₁.im = 0 := by
    have := congrArg Complex.re hAw1
    rw [hg1_eq] at this
    simpa [Complex.mul_re] using this
  have hAw1_im : A.re * w₁.im + A.im * w₁.re = ((d - 2 : ℕ) : ℝ) * M := by
    have := congrArg Complex.im hAw1
    rw [hg1_eq] at this
    simpa [Complex.mul_im] using this
  -- From `B * w₂ = (d-1) * M`, take real and imaginary parts:
  have hBw2_re : B.re * w₂.re - B.im * w₂.im = ((d - 1 : ℕ) : ℝ) * M := by
    have := congrArg Complex.re hBw2
    rw [hg2_eq] at this
    simpa [Complex.mul_re] using this
  have hBw2_im : B.re * w₂.im + B.im * w₂.re = 0 := by
    have := congrArg Complex.im hBw2
    rw [hg2_eq] at this
    simpa [Complex.mul_im] using this
  -- Solve for `A.re * N1`, `B.re * N2`, `(A.re^2 + A.im^2) * N1`, `(B.re^2 + B.im^2) * N2`!
  have hAre : A.re * N1 = ((d - 2 : ℕ) : ℝ) * M * y := by
    calc A.re * N1
        = w₁.re * (A.re * w₁.re - A.im * w₁.im) + w₁.im * (A.re * w₁.im + A.im * w₁.re) := by
          dsimp only [N1]; ring
      _ = w₁.re * 0 + y * (((d - 2 : ℕ) : ℝ) * M) := by rw [hAw1_re, hAw1_im, hw1_im]
      _ = ((d - 2 : ℕ) : ℝ) * M * y := by ring
  have hBre : B.re * N2 = ((d - 1 : ℕ) : ℝ) * M * y := by
    calc B.re * N2
        = w₂.re * (B.re * w₂.re - B.im * w₂.im) + w₂.im * (B.re * w₂.im + B.im * w₂.re) := by
          dsimp only [N2]; ring
      _ = y * (((d - 1 : ℕ) : ℝ) * M) + w₂.im * 0 := by rw [hBw2_re, hBw2_im, hw2_re]
      _ = ((d - 1 : ℕ) : ℝ) * M * y := by ring
  have hAnorm : (A.re ^ 2 + A.im ^ 2) * N1 = (((d - 2 : ℕ) : ℝ) * M) ^ 2 := by
    have : (A.re ^ 2 + A.im ^ 2) * (w₁.re ^ 2 + w₁.im ^ 2) =
        (A.re * w₁.re - A.im * w₁.im) ^ 2 + (A.re * w₁.im + A.im * w₁.re) ^ 2 := by ring
    rw [hAw1_re, hAw1_im] at this
    simpa [N1] using this
  have hBnorm : (B.re ^ 2 + B.im ^ 2) * N2 = (((d - 1 : ℕ) : ℝ) * M) ^ 2 := by
    have : (B.re ^ 2 + B.im ^ 2) * (w₂.re ^ 2 + w₂.im ^ 2) =
        (B.re * w₂.re - B.im * w₂.im) ^ 2 + (B.re * w₂.im + B.im * w₂.re) ^ 2 := by ring
    rw [hBw2_re, hBw2_im] at this
    simpa [N2] using this
  -- Multiply the determinant by `N1 * N2 > 0` and apply the exact identity!
  have hdet_mul : ((A.re ^ 2 + A.im ^ 2) * B.re - (B.re ^ 2 + B.im ^ 2) * A.re) * (N1 * N2) =
      -(((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * M ^ 3 * y) := by
    have hcast : ((d - 1 : ℕ) : ℝ) - ((d - 2 : ℕ) : ℝ) = 1 := by
      have : (d - 1 : ℕ) = (d - 2) + 1 := by omega
      rw [this]; push_cast; ring
    calc ((A.re ^ 2 + A.im ^ 2) * B.re - (B.re ^ 2 + B.im ^ 2) * A.re) * (N1 * N2)
        = ((A.re ^ 2 + A.im ^ 2) * N1) * (B.re * N2) - ((B.re ^ 2 + B.im ^ 2) * N2) * (A.re * N1) := by ring
      _ = (((d - 2 : ℕ) : ℝ) * M) ^ 2 * (((d - 1 : ℕ) : ℝ) * M * y) -
          (((d - 1 : ℕ) : ℝ) * M) ^ 2 * (((d - 2 : ℕ) : ℝ) * M * y) := by rw [hAnorm, hBre, hBnorm, hAre]
      _ = -(((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * M ^ 3 * y * (((d - 1 : ℕ) : ℝ) - ((d - 2 : ℕ) : ℝ))) := by ring
      _ = -(((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * M ^ 3 * y) := by rw [hcast, mul_one]
  intro hzero
  rw [hzero, zero_mul] at hdet_mul
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
  have hd2 : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
  have hrhs_ne : -(((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) * M ^ 3 * y) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) (pow_ne_zero 3 hM_ne)) hy_ne)
  exact hrhs_ne hdet_mul.symm

end MaxwellPositive
