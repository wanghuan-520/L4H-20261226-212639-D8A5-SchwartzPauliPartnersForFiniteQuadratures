-- SPDX-License-Identifier: CC-BY-4.0

import Mathlib

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace FangHouProjective

noncomputable def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

noncomputable def mixCoeff (n : ℕ) (m k : Fin n) : ℂ :=
  ((Real.sqrt n)⁻¹ : ℝ) * root n ^ (m.val * k.val)

theorem norm_mixCoeff {n : ℕ} (hn : n ≠ 0) (m k : Fin n) :
    ‖mixCoeff n m k‖ = (Real.sqrt n)⁻¹ := by
  have h := Complex.norm_eq_one_of_pow_eq_one (Complex.isPrimitiveRoot_exp n hn).pow_eq_one hn
  change ‖root n‖ = 1 at h
  unfold mixCoeff
  rw [norm_mul, norm_pow, h, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem sum_fourier_powers {n : ℕ} (hn : n ≠ 0) (i j : Fin n) :
    (∑ k : Fin n, conj (root n ^ (i.val * k.val)) * root n ^ (j.val * k.val)) =
      if i = j then (n : ℂ) else 0 := by
  classical
  let z := root n
  have hp : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
  have hzne : z ≠ 0 := Complex.exp_ne_zero _
  have hz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one hn
  have hc : conj z = z⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hzne).mpr
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  let d : ℤ := (j.val : ℤ) - (i.val : ℤ)
  have hterm (k : Fin n) :
      conj (z ^ (i.val * k.val)) * z ^ (j.val * k.val) = (z ^ d) ^ k.val := by
    rw [map_pow, hc, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast z (j.val * k.val),
      ← zpow_add₀ hzne, ← zpow_natCast (z ^ d) k.val, ← zpow_mul]
    congr 1
    dsimp [d]
    ring
  change (∑ k : Fin n, conj (z ^ (i.val * k.val)) * z ^ (j.val * k.val)) = _
  simp_rw [hterm]
  by_cases he : i = j
  · subst j
    simp [d]
  · rw [ite_eq_right he, Fin.sum_univ_eq_sum_range (fun k : ℕ => (z ^ d) ^ k)]
    have h1 : z ^ d ≠ 1 := by
      intro hd
      have hdiv := (hp.zpow_eq_one_iff_dvd d).mp hd
      have hupper : d < (n : ℤ) := by dsimp [d]; omega
      have hlower : -(n : ℤ) < d := by dsimp [d]; omega
      have hd0 : d = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
      apply he
      apply Fin.ext
      dsimp [d] at hd0
      omega
    have hpow : (z ^ d) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
    have hprod := geom_sum_mul (z ^ d) n
    rw [hpow, sub_self] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr h1)

/-- Fourier mixing of an orthonormal family gives another orthonormal family. -/
theorem orthonormal_fourier_mix {n : ℕ} (hn : n ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : Fin n → E} (hu : Orthonormal ℂ u) :
    Orthonormal ℂ (fun m : Fin n => ∑ k : Fin n, mixCoeff n m k • u k) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [hu.inner_sum]
  have hfactor : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    rw [← pow_two, ← Complex.ofReal_pow, inv_pow, hs]
    simp
  simp only [mixCoeff, map_mul, Complex.conj_ofReal]
  simp_rw [show ∀ a b c : ℂ, a * b * (a * c) = (a*a)*(b*c) from by intros; ring]
  rw [← Finset.mul_sum, sum_fourier_powers hn, hfactor]
  by_cases h : i = j
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp [h, hn']
  · simp [h]

/-- Constant-modulus coefficients give the same mixture magnitude at a point
where at most one summand is nonzero. -/
theorem norm_fourier_mix_eq {n : ℕ} (hn : n ≠ 0) (a : Fin n → ℂ)
    (hdis : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) (i j : Fin n) :
    ‖∑ k : Fin n, mixCoeff n i k * a k‖ = ‖∑ k : Fin n, mixCoeff n j k * a k‖ := by
  classical
  by_cases h : ∃ k, a k ≠ 0
  · obtain ⟨k, hk⟩ := h
    have hsum (m : Fin n) : (∑ l : Fin n, mixCoeff n m l * a l) = mixCoeff n m k * a k := by
      refine Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun l _ hne => ?_)
      rw [(hdis l k hne).resolve_right hk, mul_zero]
    rw [hsum, hsum, norm_mul, norm_mul, norm_mixCoeff hn, norm_mixCoeff hn]
  · push Not at h
    simp [h]

end FangHouProjective

#print axioms FangHouProjective.orthonormal_fourier_mix
#print axioms FangHouProjective.norm_fourier_mix_eq
