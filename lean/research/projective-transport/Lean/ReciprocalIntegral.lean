-- SPDX-License-Identifier: CC-BY-4.0

import BoundaryKernel

open MeasureTheory Complex
open scoped FourierTransform Real

namespace FangHouProjective

noncomputable def fresnelConst (u : ℝ) : ℂ :=
  1 / (regulated u 0) ^ (1 / 2 : ℂ)

private theorem regulated_zero_ne {u : ℝ} (hu : u ≠ 0) : regulated u 0 ≠ 0 := by
  intro h
  have hc := congrArg Complex.im h
  rw [regulated_im, zero_im, neg_eq_zero] at hc
  exact hu hc

theorem fresnelConst_ne_zero {u : ℝ} (hu : u ≠ 0) : fresnelConst u ≠ 0 := by
  unfold fresnelConst
  exact one_div_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (regulated_zero_ne hu)))

private theorem reciprocal_coeff {u : ℝ} (hu : u ≠ 0) :
    -(Real.pi : ℂ) / regulated u 0 = ((-(Real.pi / u) : ℝ) : ℂ) * I := by
  apply (div_eq_iff (regulated_zero_ne hu)).mpr
  simp only [regulated, ofReal_zero, zero_sub, ofReal_neg, ofReal_div]
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  field_simp
  ring_nf
  simp

private theorem kernel_split {u : ℝ} (hu : u ≠ 0) (ξ x : ℝ) :
    kernel (regulated u 0) (ξ + x) =
      (fresnelConst u * fangHouChirp (-(2 * Real.pi) / u) ξ) *
        (wave (ξ / u) x * fangHouChirp (-(2 * Real.pi) / u) x) := by
  unfold kernel fresnelConst
  rw [reciprocal_coeff hu]
  have h :
      exp (((-(Real.pi / u) : ℝ) : ℂ) * I * (↑(ξ + x) : ℂ)^2) =
        fangHouChirp (-(2 * Real.pi) / u) ξ *
          (wave (ξ / u) x * fangHouChirp (-(2 * Real.pi) / u) x) := by
    unfold wave fangHouChirp
    rw [← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  rw [h, mul_assoc]

/-- Exact Fourier inversion transport in the cycle-frequency convention. -/
theorem reciprocal_integral (f : SchwartzMap ℝ ℂ) (u ξ : ℝ) (hu : u ≠ 0) :
    𝓕 (fun y : ℝ => fangHouChirp (2 * Real.pi * u) y * 𝓕 (f : ℝ → ℂ) y) ξ =
      fresnelConst u * fangHouChirp (-(2 * Real.pi) / u) ξ *
        𝓕 (fun x : ℝ => fangHouChirp (-(2 * Real.pi) / u) x * f x) (ξ / u) := by
  rw [gaussian_fubini_boundary f u ξ hu, fourier_wave, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel_split hu ξ x]
  ring

end FangHouProjective

#print axioms FangHouProjective.reciprocal_integral
