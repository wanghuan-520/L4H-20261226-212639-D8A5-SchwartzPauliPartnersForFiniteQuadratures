-- SPDX-License-Identifier: CC-BY-4.0

import Target

open MeasureTheory Complex Filter
open scoped FourierTransform Real Topology

namespace FangHouProjective

noncomputable def wave (ξ x : ℝ) : ℂ := exp (((( -2 * Real.pi * x * ξ : ℝ) : ℂ)) * I)

noncomputable def gaussian (b : ℂ) (x : ℝ) : ℂ := exp (-Real.pi * b * x^2)

noncomputable def kernel (b : ℂ) (ξ : ℝ) : ℂ :=
  1 / b ^ (1 / 2 : ℂ) * exp (-Real.pi / b * ξ^2)

theorem fourier_wave (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x, wave ξ x * f x := by
  simpa only [wave, smul_eq_mul] using Real.fourier_real_eq_integral_exp_smul f ξ

theorem wave_add (ξ x y : ℝ) : wave (ξ + x) y = wave ξ y * wave x y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_wave (ξ x : ℝ) : ‖wave ξ x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_wave : Continuous (fun p : ℝ × ℝ => wave p.1 p.2) := by
  unfold wave
  fun_prop

theorem continuous_gaussian (b : ℂ) : Continuous (gaussian b) := by
  unfold gaussian
  fun_prop

/-- The chirped Fourier transform with a strictly positive real Gaussian regulator. -/
theorem gaussian_fubini (f : SchwartzMap ℝ ℂ) {b : ℂ} (hb : 0 < b.re) (ξ : ℝ) :
    𝓕 (fun y : ℝ => gaussian b y * 𝓕 (f : ℝ → ℂ) y) ξ =
      ∫ x : ℝ, kernel b (ξ + x) * f x := by
  have hgb : Integrable (gaussian b) := by
    unfold gaussian
    have h : 0 < ((Real.pi : ℂ) * b).re := by
      rw [Complex.re_ofReal_mul]
      exact mul_pos Real.pi_pos hb
    simpa only [neg_mul] using integrable_cexp_neg_mul_sq h
  let H (y x : ℝ) := wave (ξ+x) y * (gaussian b y * f x)
  have hH : Integrable (Function.uncurry H) ((volume : Measure ℝ).prod volume) := by
    apply (hgb.norm.mul_prod f.integrable.norm).mono
    · apply Continuous.aestronglyMeasurable
      have hp : Continuous (fun p : ℝ × ℝ => wave (ξ + p.2) p.1) :=
        continuous_wave.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)
      exact hp.mul (((continuous_gaussian b).comp continuous_fst).mul
        (f.continuous.comp continuous_snd))
    · filter_upwards with p
      simp [Function.uncurry, H, norm_mul, norm_wave]
  calc
    _ = ∫ y, ∫ x, H y x := by
      rw [fourier_wave]
      apply integral_congr_ae
      filter_upwards with y
      rw [fourier_wave, ← mul_assoc, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [H]
      rw [wave_add, show wave y x = wave x y from by
        unfold wave
        congr 1
        push_cast
        ring]
      ring
    _ = ∫ x, ∫ y, H y x := integral_integral_swap hH
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [H]
      simp_rw [← mul_assoc, integral_mul_const]
      rw [← fourier_wave]
      exact congrArg (· * f x) (congrFun (fourier_gaussian_pi hb) (ξ + x))

end FangHouProjective

#print axioms FangHouProjective.gaussian_fubini
