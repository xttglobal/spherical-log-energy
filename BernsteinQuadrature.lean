/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BernsteinMoments

noncomputable section
namespace SphericalLogEnergy.Gauss
open Real Set Metric MeasureTheory AddCircle Polynomial.Chebyshev

local instance : Fact (0 < 2*π) := ⟨by positivity⟩

private theorem moment_even (F : ℂ → ℂ) (n : ℤ) :
    circleMoment (F ∘ joukowski) (-n) 1 = circleMoment (F ∘ joukowski) n 1 := by
  unfold circleMoment
  rw [← circleAverage_zero_one_congr_inv (f := fun z : ℂ => z^(-n)*(F ∘ joukowski) z)]
  congr 1
  funext z
  simp [Function.comp_def,joukowski,inv_zpow,zpow_neg,add_comm]

private theorem fourier_at_angle (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2*π)) = Complex.exp (((n:ℂ)*θ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

private theorem joukowski_at_angle (θ : ℝ) :
    joukowski (toCircle (θ : AddCircle (2*π))) = (cos θ : ℂ) := by
  rw [← fourier_one,fourier_at_angle,Int.cast_one,one_mul,joukowski,
    ← Complex.exp_neg,Complex.ofReal_cos]
  rw [show -((θ:ℂ)*Complex.I) = -(θ:ℂ)*Complex.I by ring,← Complex.two_cos]
  ring

/-- A holomorphic pullback to the closed annulus between the unit circle and the
outer contour gives a Chebyshev series for the original function on the real interval. -/
theorem bernstein_chebyshev_series (F : ℂ → ℂ) {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    (hd : ∀ z ∈ closedBall (0:ℂ) ρ \ ball 0 1,
      DifferentiableAt ℂ (F ∘ joukowski) z)
    (hbound : ∀ z : ℂ, ‖z‖ = ρ → ‖F (joukowski z)‖ ≤ M) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 2*M*(ρ⁻¹)^n) ∧
      ∀ x ∈ Icc (-1:ℝ) 1, HasSum (fun n : ℕ => a n*(T ℂ (n:ℤ)).eval (x:ℂ)) (F x) := by
  let g := F ∘ joukowski
  have hunit (z : Circle) : (z:ℂ) ∈ closedBall (0:ℂ) ρ \ ball 0 1 := by
    simp [mem_closedBall,mem_ball,hρ.le]
  let f : C(AddCircle (2*π),ℂ) := ⟨onUnitCircle g, by
    apply continuous_iff_continuousAt.mpr
    intro x
    change ContinuousAt (g ∘ (fun y : AddCircle (2*π) => ((toCircle y):ℂ))) x
    exact ContinuousAt.comp (f := fun y : AddCircle (2*π) => ((toCircle y):ℂ)) (g := g)
      (hd _ (hunit (toCircle x))).continuousAt
      (continuous_subtype_val.comp continuous_toCircle).continuousAt⟩
  let c := fourierCoeff f
  have hc (n : ℤ) : c n = circleMoment g n 1 := circleMoment_fourier g n
  have he (n : ℤ) : c (-n) = c n := by rw [hc,hc]; exact moment_even F n
  have hb (n : ℕ) : ‖c n‖ ≤ M*(ρ⁻¹)^n := by
    rw [hc,← circleMoment_eq zero_lt_one hρ.le hd]
    exact (circleMoment_norm (zero_lt_one.trans hρ) hbound (n:ℤ)).trans_eq
      (by simp [zpow_neg,inv_pow,mul_comm])
  have hq : ρ⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hρ)).mpr hρ
  have hs : Summable (fun n : ℕ => c n) := Summable.of_norm_bounded
    (((hasSum_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hρ).le) hq).mul_left M).summable) hb
  have hs' : Summable c := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hs,by simpa only [he] using hs⟩
  let a (n : ℕ) := if n = 0 then c 0 else 2*c n
  refine ⟨a,?_,?_⟩
  · intro n
    by_cases h : n = 0
    · subst n
      simpa [a] using (hb 0).trans (by nlinarith : M*(ρ⁻¹)^0 ≤ 2*M*(ρ⁻¹)^0)
    · rw [show a n = 2*c n by simp [a,h],norm_mul]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hb n) (by norm_num : (0:ℝ) ≤ 2)
  · intro x hx
    let θ := arccos x
    have hθ : cos θ = x := cos_arccos hx.1 hx.2
    let y : AddCircle (2*π) := θ
    have hfy : f y = F x := by change F (joukowski (toCircle (θ : AddCircle (2*π)))) = F x
                               rw [joukowski_at_angle,hθ]
    have h := (has_pointwise_sum_fourier_series_of_summable (f := f) hs' y).nat_add_neg
    have he0 := hasSum_ite_eq (0:ℕ) (c 0)
    have h' := h.sub he0
    simp only [hfy,fourier_zero,smul_eq_mul,mul_one,c,add_sub_cancel_right] at h'
    apply h'.congr_fun
    intro n
    symm
    change c (n:ℤ)*fourier (n:ℤ) y + c (-(n:ℤ))*fourier (-(n:ℤ)) y -
      (if n = 0 then c 0 else 0) = a n*(T ℂ (n:ℤ)).eval (x:ℂ)
    by_cases hn : n = 0
    · subst n
      simp [a]
    · rw [if_neg hn,sub_zero,he,← mul_add,show a n = 2*c n by simp [a,hn],← hθ,
        Complex.ofReal_cos,T_complex_cos,fourier_at_angle,fourier_at_angle,Int.cast_neg,neg_mul,
        ← Complex.two_cos]
      ring

theorem quadrature_bernstein_error (F : ℂ → ℂ) {ρ M : ℝ} (hρ : 1 < ρ) (hM : 0 ≤ M)
    (hi : IntervalIntegrable (fun x : ℝ => F x) volume (-1) 1)
    (hd : ∀ z ∈ closedBall (0:ℂ) ρ \ ball 0 1, DifferentiableAt ℂ (F ∘ joukowski) z)
    (hbound : ∀ z : ℂ, ‖z‖ = ρ → ‖F (joukowski z)‖ ≤ M) :
    ‖(∫ x in (-1:ℝ)..1, F x)-∑ i, (weight i:ℂ)*F (node i)‖ ≤
      4*((2*M*(ρ⁻¹)^192)*(1-ρ⁻¹)⁻¹) := by
  obtain ⟨a,ha,hf⟩ := bernstein_chebyshev_series F hρ hM hd hbound
  exact quadrature_chebyshev_error hi (inv_nonneg.mpr (zero_lt_one.trans hρ).le)
    ((inv_lt_one₀ (zero_lt_one.trans hρ)).mpr hρ) ha hf

end SphericalLogEnergy.Gauss
