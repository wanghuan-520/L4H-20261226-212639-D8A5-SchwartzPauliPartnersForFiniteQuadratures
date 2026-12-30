-- SPDX-License-Identifier: CC-BY-4.0

import FrozenAmplitude

open MeasureTheory
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace FangHouProjective

noncomputable def conjSchwartz (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

theorem conjSchwartz_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    conjSchwartz f x = conj (f x) := rfl

private theorem conj_chirp (s x : ℝ) :
    conj (fangHouChirp s x) = fangHouChirp (-s) x := by
  rw [fangHouChirp, fangHouChirp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, ← neg_mul, ← Complex.ofReal_neg]
  apply congrArg Complex.exp
  rw [neg_mul, neg_div]

theorem pointAmplitude_conj_some (s : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    pointAmplitude (some s) (conjSchwartz f) x = conj (pointAmplitude (some (-s)) f (-x)) := by
  rw [pointAmplitude_some, pointAmplitude_some, Real.fourier_eq', Real.fourier_eq',
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [conjSchwartz_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, conj_chirp, neg_neg,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul,
    ← Complex.ofReal_neg]
  apply congrArg (fun z : ℂ => z * (fangHouChirp s y * conj (f y)))
  apply congrArg Complex.exp
  simp

theorem sameLaw_conj (d : Option ℝ) (f g : SchwartzMap ℝ ℂ)
    (h : fangHouSameLaw (d.map Neg.neg) (fangHouSchwartzL2 f) (fangHouSchwartzL2 g)) :
    fangHouSameLaw d (fangHouSchwartzL2 (conjSchwartz f)) (fangHouSchwartzL2 (conjSchwartz g)) := by
  apply (sameLaw_iff_point d _ _).mpr
  have hp := (sameLaw_iff_point (d.map Neg.neg) _ _).mp h
  intro x
  cases d with
  | none =>
    change ‖conjSchwartz f x‖ = ‖conjSchwartz g x‖
    simpa only [conjSchwartz_apply, Complex.norm_conj, Option.map_none, pointAmplitude] using hp x
  | some s =>
    simpa only [pointAmplitude_conj_some, Complex.norm_conj, Option.map_some] using hp (-x)

theorem inner_conjSchwartz (f g : SchwartzMap ℝ ℂ) :
    inner ℂ (fangHouSchwartzL2 (conjSchwartz f)) (fangHouSchwartzL2 (conjSchwartz g)) =
      inner ℂ (fangHouSchwartzL2 g) (fangHouSchwartzL2 f) := by
  simp only [fangHouSchwartzL2, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(conjSchwartz f).coeFn_toLp 2 (volume : Measure ℝ),
    (conjSchwartz g).coeFn_toLp 2 (volume : Measure ℝ),
    f.coeFn_toLp 2 (volume : Measure ℝ), g.coeFn_toLp 2 (volume : Measure ℝ)]
    with y hf hg hf' hg'
  rw [hf, hg, hf', hg', conjSchwartz_apply, conjSchwartz_apply]
  simp [RCLike.inner_apply, mul_comm]

theorem orthonormal_sameLaw_conj {ι κ : Type*} (directions : ι → Option ℝ)
    (u : κ → SchwartzMap ℝ ℂ)
    (hu : Orthonormal ℂ (fun k => fangHouSchwartzL2 (u k)))
    (h : ∀ d i j, fangHouSameLaw ((directions d).map Neg.neg)
      (fangHouSchwartzL2 (u i)) (fangHouSchwartzL2 (u j))) :
    Orthonormal ℂ (fun k => fangHouSchwartzL2 (conjSchwartz (u k))) ∧
      ∀ d i j, fangHouSameLaw (directions d)
        (fangHouSchwartzL2 (conjSchwartz (u i))) (fangHouSchwartzL2 (conjSchwartz (u j))) := by
  classical
  refine ⟨?_, fun d i j => sameLaw_conj (directions d) _ _ (h d i j)⟩
  rw [orthonormal_iff_ite] at hu ⊢
  intro i j
  rw [inner_conjSchwartz]
  simpa only [eq_comm (a := j) (b := i)] using hu j i

end FangHouProjective

#print axioms FangHouProjective.orthonormal_sameLaw_conj
