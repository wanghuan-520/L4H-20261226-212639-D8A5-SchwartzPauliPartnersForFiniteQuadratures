-- SPDX-License-Identifier: CC-BY-4.0

import Target

open MeasureTheory
open scoped FourierTransform InnerProductSpace ComplexConjugate ContDiff

namespace FangHouProjective

private theorem phase_temperate :
    Function.HasTemperateGrowth (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) := by
  let e : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
  have he (t : ℝ) : HasDerivAt e (e t * Complex.I) t := by
    have h : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h.cexp
  have hp (n : ℕ) : iteratedDeriv n e = fun t => e t * Complex.I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [((he t).mul_const (Complex.I ^ n)).deriv, pow_succ']
      exact mul_assoc _ _ _
  have hsmooth : ContDiff ℝ ∞ e := by
    change ContDiff ℝ ∞ (fun t => Complex.exp (Complex.ofRealCLM t * Complex.I))
    fun_prop
  refine ⟨hsmooth, fun n => ⟨0, 1, fun t => ?_⟩⟩
  change ‖iteratedFDeriv ℝ n e t‖ ≤ (1 : ℝ) * (1 + ‖t‖) ^ (0 : ℕ)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp, norm_mul, norm_pow]
  simp [e, Complex.norm_exp_ofReal_mul_I]

theorem chirp_temperate (s : ℝ) : (fangHouChirp s).HasTemperateGrowth := by
  have h : (fun x : ℝ => s * x ^ 2 / 2).HasTemperateGrowth := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact phase_temperate.comp h

noncomputable def chirp (s : ℝ) := SchwartzMap.smulLeftCLM ℂ (fangHouChirp s)

theorem chirp_apply (s : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    chirp s f x = fangHouChirp s x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (chirp_temperate s) f x

noncomputable def pointAmplitude (d : Option ℝ) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  match d with
  | none => f
  | some s => 𝓕 (chirp s f)

theorem amplitude_eq_schwartz (d : Option ℝ) (f : SchwartzMap ℝ ℂ) :
    fangHouAmplitude d (fangHouSchwartzL2 f) = fangHouSchwartzL2 (pointAmplitude d f) := by
  cases d with
  | none => rfl
  | some s =>
    unfold fangHouAmplitude pointAmplitude
    rw [← show 𝓕 (fangHouSchwartzL2 (chirp s f)) = fangHouSchwartzL2 (𝓕 (chirp s f)) from
      SchwartzMap.toLp_fourier_eq (chirp s f)]
    change (Lp.fourierTransformₗᵢ ℝ ℂ) _ = (Lp.fourierTransformₗᵢ ℝ ℂ) _
    apply congrArg (Lp.fourierTransformₗᵢ ℝ ℂ)
    apply Lp.ext
    filter_upwards [(fangHouChirp_memLp s (fangHouSchwartzL2 f)).coeFn_toLp,
      f.coeFn_toLp 2 (volume : Measure ℝ), (chirp s f).coeFn_toLp 2 (volume : Measure ℝ)]
      with x hx hf hc
    refine hx.trans ?_
    change fangHouChirp s x * (f.toLp 2 (volume : Measure ℝ)) x =
      ((chirp s f).toLp 2 (volume : Measure ℝ)) x
    rw [hf, hc, chirp_apply]

theorem sameLaw_iff_point (d : Option ℝ) (f g : SchwartzMap ℝ ℂ) :
    fangHouSameLaw d (fangHouSchwartzL2 f) (fangHouSchwartzL2 g) ↔
      ∀ x, ‖pointAmplitude d f x‖ = ‖pointAmplitude d g x‖ := by
  unfold fangHouSameLaw
  simp only [amplitude_eq_schwartz]
  have hf := (pointAmplitude d f).coeFn_toLp 2 (volume : Measure ℝ)
  have hg := (pointAmplitude d g).coeFn_toLp 2 (volume : Measure ℝ)
  constructor
  · intro h
    have hpoint : (fun x : ℝ => ‖pointAmplitude d f x‖^2) =ᵐ[volume]
        (fun x : ℝ => ‖pointAmplitude d g x‖^2) := by
      filter_upwards [h, hf, hg] with x hx hfx hgx
      change ‖(fangHouSchwartzL2 (pointAmplitude d f)) x‖^2 =
        ‖(fangHouSchwartzL2 (pointAmplitude d g)) x‖^2 at hx
      simpa only [fangHouSchwartzL2, hfx, hgx] using hx
    have hfun := Measure.eq_of_ae_eq hpoint ((pointAmplitude d f).continuous.norm.pow 2)
      ((pointAmplitude d g).continuous.norm.pow 2)
    intro x
    have he := congrFun hfun x
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with heq | hneg
    · exact heq
    · linarith [norm_nonneg (pointAmplitude d f x), norm_nonneg (pointAmplitude d g x)]
  · intro h
    filter_upwards [hf, hg] with x hfx hgx
    change ‖(pointAmplitude d f).toLp 2 (volume : Measure ℝ) x‖^2 =
      ‖(pointAmplitude d g).toLp 2 (volume : Measure ℝ) x‖^2
    rw [hfx, hgx, h x]

theorem pointAmplitude_some (s : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    pointAmplitude (some s) f x =
      𝓕 (fun y : ℝ => fangHouChirp s y * f y) x := by
  change 𝓕 (⇑(chirp s f)) x = _
  rw [← show (fun y : ℝ => fangHouChirp s y * f y) = ⇑(chirp s f) from
    (funext (chirp_apply s f)).symm]

end FangHouProjective

#print axioms FangHouProjective.sameLaw_iff_point
