-- SPDX-License-Identifier: CC-BY-4.0

import GaussianKernel

open MeasureTheory Complex Filter
open scoped FourierTransform Real Topology

namespace FangHouProjective

noncomputable def regulated (u t : ℝ) : ℂ := (t : ℂ) - (u : ℂ) * I

theorem regulated_re (u t : ℝ) : (regulated u t).re = t := by simp [regulated]

theorem regulated_im (u t : ℝ) : (regulated u t).im = -u := by simp [regulated]

theorem gaussian_regulated_zero (u y : ℝ) :
    gaussian (regulated u 0) y = fangHouChirp (2 * Real.pi * u) y := by
  unfold gaussian regulated fangHouChirp
  congr 1
  push_cast
  ring

theorem norm_gaussian_regulated_le (u t y : ℝ) (ht : 0 ≤ t) :
    ‖gaussian (regulated u t) y‖ ≤ 1 := by
  rw [gaussian, norm_exp, ← Real.exp_zero, Real.exp_le_exp]
  rw [← ofReal_pow, mul_comm _ ((y ^ 2 : ℝ) : ℂ), re_ofReal_mul,
    neg_mul, neg_re, re_ofReal_mul, regulated_re]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le ht))

theorem norm_kernel_regulated_le (u t y : ℝ) (hu : u ≠ 0) (ht : 0 ≤ t) :
    ‖kernel (regulated u t) y‖ ≤ 1 / Real.sqrt |u| := by
  have hnorm : |u| ≤ ‖regulated u t‖ := by
    simpa only [regulated_im, abs_neg] using abs_im_le_norm (regulated u t)
  have hpos : 0 < |u| := abs_pos.mpr hu
  have hexp : ‖exp (-Real.pi / regulated u t * y^2)‖ ≤ 1 := by
    rw [norm_exp, ← Real.exp_zero, Real.exp_le_exp]
    rw [← ofReal_pow, mul_comm _ ((y ^ 2 : ℝ) : ℂ), re_ofReal_mul, neg_div, neg_re, div_re]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero, regulated_re]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (neg_nonpos.mpr (div_nonneg (mul_nonneg Real.pi_pos.le ht) (normSq_nonneg _)))
  unfold kernel
  rw [norm_mul, norm_div, norm_one, ← show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
    norm_cpow_real, ← Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (by
    rw [mul_one]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hnorm))

private noncomputable def ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem ε_positive (n : ℕ) : 0 < ε n := by unfold ε; positivity

private theorem ε_tendsto_zero : Tendsto ε atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem continuousAt_regulated_kernel (u y : ℝ) (hu : u ≠ 0) :
    ContinuousAt (fun t : ℝ => kernel (regulated u t) y) 0 := by
  have hz : regulated u 0 ∈ slitPlane := by
    rw [mem_slitPlane_iff, regulated_im]
    exact Or.inr (neg_ne_zero.mpr hu)
  have hR : Continuous (regulated u) := by unfold regulated; fun_prop
  have hpow : ContinuousAt (fun t : ℝ => regulated u t ^ (1 / 2 : ℂ)) 0 :=
    (continuousAt_cpow_const hz).comp hR.continuousAt
  unfold kernel
  exact (continuousAt_const.div hpow (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz)))).mul
    (continuous_exp.continuousAt.comp
      ((continuousAt_const.div hR.continuousAt (slitPlane_ne_zero hz)).mul continuousAt_const))

/-- The complex Gaussian kernel remains valid at the purely imaginary boundary. -/
theorem gaussian_fubini_boundary (f : SchwartzMap ℝ ℂ) (u ξ : ℝ) (hu : u ≠ 0) :
    𝓕 (fun y : ℝ => fangHouChirp (2 * Real.pi * u) y * 𝓕 (f : ℝ → ℂ) y) ξ =
      ∫ x : ℝ, kernel (regulated u 0) (ξ + x) * f x := by
  let F : SchwartzMap ℝ ℂ := 𝓕 f
  have hF (y : ℝ) : F y = 𝓕 (f : ℝ → ℂ) y := rfl
  have hl : Tendsto
      (fun n : ℕ => ∫ y, wave ξ y * (gaussian (regulated u (ε n)) y * F y))
      atTop (𝓝 (∫ y, wave ξ y * (fangHouChirp (2 * Real.pi * u) y * F y))) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖F y‖)
    · intro n
      exact ((continuous_wave.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_gaussian _).mul F.continuous)).aestronglyMeasurable
    · exact F.integrable.norm
    · intro n
      filter_upwards with y
      rw [norm_mul, norm_wave, one_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_gaussian_regulated_le u (ε n) y (ε_positive n).le)
    · filter_upwards with y
      have hcont : Continuous (fun t : ℝ => gaussian (regulated u t) y) := by
        unfold gaussian regulated
        fun_prop
      simpa only [Function.comp_def, gaussian_regulated_zero] using
        (tendsto_const_nhds (x := wave ξ y)).mul ((hcont.continuousAt.tendsto.comp ε_tendsto_zero).mul
          (tendsto_const_nhds (x := F y)))
  have hr : Tendsto
      (fun n : ℕ => ∫ x, kernel (regulated u (ε n)) (ξ + x) * f x)
      atTop (𝓝 (∫ x, kernel (regulated u 0) (ξ + x) * f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (1 / Real.sqrt |u|) * ‖f x‖)
    · intro n
      have hc : Continuous (fun x : ℝ => kernel (regulated u (ε n)) (ξ + x)) := by
        unfold kernel
        fun_prop
      exact (hc.mul f.continuous).aestronglyMeasurable
    · exact f.integrable.norm.const_mul _
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_kernel_regulated_le u (ε n) (ξ + x) hu
        (ε_positive n).le) (norm_nonneg _)
    · filter_upwards with x
      exact ((continuousAt_regulated_kernel u (ξ + x) hu).tendsto.comp ε_tendsto_zero).mul
        tendsto_const_nhds
  have heq (n : ℕ) :
      (∫ y, wave ξ y * (gaussian (regulated u (ε n)) y * F y)) =
        ∫ x, kernel (regulated u (ε n)) (ξ + x) * f x := by
    simpa only [fourier_wave, ← hF] using
      (gaussian_fubini f (by rw [regulated_re]; exact ε_positive n) ξ)
  rw [fourier_wave]
  simp_rw [← hF]
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall heq)) hr

end FangHouProjective

#print axioms FangHouProjective.gaussian_fubini_boundary
