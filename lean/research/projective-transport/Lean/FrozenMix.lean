-- SPDX-License-Identifier: CC-BY-4.0

import FrozenAmplitude
import FourierMix

open MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace FangHouProjective

private noncomputable def pointAmplitudeLinear (d : Option ℝ) :
    SchwartzMap ℝ ℂ →ₗ[ℂ] SchwartzMap ℝ ℂ :=
  match d with
  | none => LinearMap.id
  | some s => (FourierTransform.fourierₗ ℂ (SchwartzMap ℝ ℂ)).comp (chirp s).toLinearMap

private theorem pointAmplitudeLinear_apply (d : Option ℝ) (f : SchwartzMap ℝ ℂ) :
    pointAmplitudeLinear d f = pointAmplitude d f := by
  cases d <;> rfl

noncomputable def mixSchwartz {n : ℕ} (u : Fin n → SchwartzMap ℝ ℂ) (m : Fin n) :
    SchwartzMap ℝ ℂ :=
  ∑ k : Fin n, mixCoeff n m k • u k

/-- Pointwise disjointness of each measured family is sufficient for the Fourier mixtures
to be orthonormal Schwartz states with equal frozen measurement laws. -/
theorem orthonormal_sameLaw_mixSchwartz {n : ℕ} (hn : n ≠ 0)
    {ι : Type*} (directions : ι → Option ℝ) (u : Fin n → SchwartzMap ℝ ℂ)
    (hu : Orthonormal ℂ (fun k => fangHouSchwartzL2 (u k)))
    (hdis : ∀ d x i j, i ≠ j →
      pointAmplitude (directions d) (u i) x = 0 ∨
      pointAmplitude (directions d) (u j) x = 0) :
    Orthonormal ℂ (fun m => fangHouSchwartzL2 (mixSchwartz u m)) ∧
      ∀ d i j, fangHouSameLaw (directions d)
        (fangHouSchwartzL2 (mixSchwartz u i)) (fangHouSchwartzL2 (mixSchwartz u j)) := by
  let toLp := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  constructor
  · change Orthonormal ℂ (fun m => toLp (mixSchwartz u m))
    simp only [mixSchwartz, map_sum, map_smul]
    exact orthonormal_fourier_mix hn hu
  · intro d i j
    apply (sameLaw_iff_point (directions d) _ _).mpr
    intro x
    have happ (m : Fin n) :
        pointAmplitude (directions d) (mixSchwartz u m) x =
          ∑ k : Fin n, mixCoeff n m k * pointAmplitude (directions d) (u k) x := by
      rw [← pointAmplitudeLinear_apply]
      simp [mixSchwartz, pointAmplitudeLinear_apply, smul_eq_mul]
    rw [happ, happ]
    exact norm_fourier_mix_eq hn _ (hdis d x) i j

end FangHouProjective

#print axioms FangHouProjective.orthonormal_sameLaw_mixSchwartz
