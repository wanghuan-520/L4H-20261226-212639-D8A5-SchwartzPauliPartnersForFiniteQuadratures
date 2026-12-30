-- SPDX-License-Identifier: CC-BY-4.0

import ReciprocalIntegral
import FrozenAmplitude

open MeasureTheory
open scoped FourierTransform Real InnerProductSpace

namespace FangHouProjective

/-- The measurement direction seen before applying the cycle-normalized Fourier transform. -/
noncomputable def reciprocalDirection : Option ℝ → Option ℝ
  | none => some 0
  | some s => if s = 0 then none else some (-(4 * Real.pi^2) / s)

theorem pointAmplitude_zero (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    pointAmplitude (some 0) f x = (𝓕 f : SchwartzMap ℝ ℂ) x := by
  rw [pointAmplitude_some]
  simp [fangHouChirp]
  rfl

theorem pointAmplitude_fourier_zero (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    pointAmplitude (some 0) (𝓕 f) x = f (-x) := by
  rw [pointAmplitude_zero]
  change 𝓕 (⇑(𝓕 f : SchwartzMap ℝ ℂ)) x = f (-x)
  have hinv :
      𝓕⁻ (⇑(𝓕 f : SchwartzMap ℝ ℂ)) (-x) = f (-x) := by
    rw [← SchwartzMap.fourierInv_coe]
    rw [FourierTransform.fourierInv_fourier_eq]
  simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hinv

theorem pointAmplitude_fourier_nonzero (f : SchwartzMap ℝ ℂ) {s : ℝ}
    (hs : s ≠ 0) (x : ℝ) :
    pointAmplitude (some s) (𝓕 f) x =
      fresnelConst (s / (2 * Real.pi)) * fangHouChirp (-(4 * Real.pi^2) / s) x *
        pointAmplitude (some (-(4 * Real.pi^2) / s)) f (x / (s / (2 * Real.pi))) := by
  let u := s / (2 * Real.pi)
  have hu : u ≠ 0 := div_ne_zero hs (by positivity)
  have hs' : 2 * Real.pi * u = s := by
    dsimp only [u]
    field_simp [Real.pi_ne_zero]
  have hneg : -(2 * Real.pi) / u = -(4 * Real.pi^2) / s := by
    dsimp only [u]
    field_simp [Real.pi_ne_zero, hs]
    ring
  simp only [pointAmplitude_some]
  simpa only [hs', hneg, SchwartzMap.fourier_coe] using reciprocal_integral f u x hu

/-- Equality of the frozen quadrature laws transports under the Fourier transform,
with reciprocal slope and interchange of momentum and position. -/
theorem sameLaw_fourier (d : Option ℝ) (f g : SchwartzMap ℝ ℂ)
    (h : fangHouSameLaw (reciprocalDirection d) (fangHouSchwartzL2 f) (fangHouSchwartzL2 g)) :
    fangHouSameLaw d (fangHouSchwartzL2 (𝓕 f)) (fangHouSchwartzL2 (𝓕 g)) := by
  apply (sameLaw_iff_point d _ _).mpr
  have hp := (sameLaw_iff_point (reciprocalDirection d) f g).mp h
  intro x
  cases d with
  | none =>
    change ∀ x, ‖pointAmplitude (some 0) f x‖ = ‖pointAmplitude (some 0) g x‖ at hp
    change ‖(𝓕 f : SchwartzMap ℝ ℂ) x‖ = ‖(𝓕 g : SchwartzMap ℝ ℂ) x‖
    simpa only [pointAmplitude_zero] using hp x
  | some s =>
    by_cases hs : s = 0
    · subst s
      rw [pointAmplitude_fourier_zero, pointAmplitude_fourier_zero]
      simpa [reciprocalDirection, pointAmplitude] using hp (-x)
    · simp only [pointAmplitude_fourier_nonzero _ hs, norm_mul]
      simpa only [reciprocalDirection, ite_eq_right hs] using
        congrArg (fun t => ‖fresnelConst (s / (2 * Real.pi))‖ *
          ‖fangHouChirp (-(4 * Real.pi^2) / s) x‖ * t) (hp (x / (s / (2 * Real.pi))))

theorem reciprocalDirection_involutive : Function.Involutive reciprocalDirection := by
  intro d
  cases d with
  | none => simp [reciprocalDirection]
  | some s =>
    by_cases hs : s = 0
    · simp [reciprocalDirection, hs]
    · have hpi : -(4 * Real.pi^2) ≠ 0 := neg_ne_zero.mpr (by positivity)
      have hq := div_ne_zero hpi hs
      simp only [reciprocalDirection, ite_eq_right hs, ite_eq_right hq, Option.some.injEq]
      field_simp

/-- The Fourier transform preserves an orthonormal witnessing family and transports all
of its frozen laws from reciprocal directions. -/
theorem orthonormal_sameLaw_fourier {ι κ : Type*} (directions : ι → Option ℝ)
    (u : κ → SchwartzMap ℝ ℂ)
    (hu : Orthonormal ℂ (fun k => fangHouSchwartzL2 (u k)))
    (h : ∀ d i j, fangHouSameLaw (reciprocalDirection (directions d))
      (fangHouSchwartzL2 (u i)) (fangHouSchwartzL2 (u j))) :
    Orthonormal ℂ (fun k => fangHouSchwartzL2 (𝓕 (u k))) ∧
      ∀ d i j, fangHouSameLaw (directions d)
        (fangHouSchwartzL2 (𝓕 (u i))) (fangHouSchwartzL2 (𝓕 (u j))) := by
  classical
  constructor
  · rw [orthonormal_iff_ite] at hu ⊢
    intro i j
    have hL (k : κ) : fangHouSchwartzL2 (𝓕 (u k)) = 𝓕 (fangHouSchwartzL2 (u k)) :=
      (SchwartzMap.toLp_fourier_eq (u k)).symm
    rw [hL i, hL j, Lp.inner_fourier_eq]
    exact hu i j
  · intro d i j
    exact sameLaw_fourier (directions d) _ _ (h d i j)

end FangHouProjective

#print axioms FangHouProjective.pointAmplitude_fourier_nonzero
#print axioms FangHouProjective.sameLaw_fourier

#print axioms FangHouProjective.orthonormal_sameLaw_fourier
