import Mathlib

open MeasureTheory

noncomputable abbrev FangHouL2 := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def fangHouChirp (s x : ℝ) : ℂ :=
  Complex.exp (((s * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)

theorem fangHouChirp_memLp (s : ℝ) (f : FangHouL2) :
    MemLp (fun x : ℝ => fangHouChirp s x * f x) 2 volume := by
  have hc : Continuous (fangHouChirp s) := by
    unfold fangHouChirp
    fun_prop
  refine (MeasureTheory.Lp.memLp f).congr_norm
    (hc.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable f)) ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_mul, fangHouChirp, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Position is none. A finite parameter s gives P + sQ, with frequency in cycles. -/
noncomputable def fangHouAmplitude (direction : Option ℝ) (f : FangHouL2) : FangHouL2 :=
  match direction with
  | none => f
  | some s =>
    MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
      (MemLp.toLp (fun x : ℝ => fangHouChirp s x * f x) (fangHouChirp_memLp s f))

def fangHouSameLaw (direction : Option ℝ) (f g : FangHouL2) : Prop :=
  (fun x : ℝ => ‖fangHouAmplitude direction f x‖ ^ (2 : ℕ)) =ᵐ[volume]
    (fun x : ℝ => ‖fangHouAmplitude direction g x‖ ^ (2 : ℕ))

noncomputable def fangHouSchwartzL2 (f : SchwartzMap ℝ ℂ) : FangHouL2 :=
  f.toLp 2 (volume : Measure ℝ)

/-- Fang and Hou, arXiv:2612.01046v1, PDF page 12, Schwartz question. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (directions : Fin n → Option ℝ),
    ∃ f g : SchwartzMap ℝ ℂ,
      ‖fangHouSchwartzL2 f‖ = 1 ∧ ‖fangHouSchwartzL2 g‖ = 1 ∧
        inner ℂ (fangHouSchwartzL2 f) (fangHouSchwartzL2 g) = 0 ∧
        ∀ j : Fin n, fangHouSameLaw (directions j) (fangHouSchwartzL2 f) (fangHouSchwartzL2 g)
