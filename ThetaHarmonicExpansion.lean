/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThetaWeierstrass
import LatticeHarmonicBound
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section
namespace SphericalLogEnergy.Triangular
open Complex Set Filter Topology Metric

private theorem spacing_pos : 0 < spacing := by unfold spacing; positivity

private theorem off_site {z : ℂ} (hz : z ∈ ball 0 spacing) (hn : z ≠ 0) : z ∉ lattice := by
  intro hl
  exact (not_le.mpr (by simpa [mem_ball_iff_norm] using hz)) (Sector.spacing_le_norm_of_lattice hl hn)

private theorem slope_nonzero {z : ℂ} (hz : z ∈ ball 0 spacing) : thetaSlope z ≠ 0 := by
  by_cases h : z = 0
  · simpa [h] using thetaSlope_zero_ne
  · exact right_ne_zero_of_mul ((thetaSlope_factor z).symm ▸ ((completed_zero z).not.mpr (off_site hz h)))

private theorem slope_log_analytic {z : ℂ} (hz : z ∈ ball 0 spacing) : AnalyticAt ℂ (logDeriv thetaSlope) z :=
  analyticAt_logDeriv (Complex.analyticOnNhd_univ_iff_differentiable.mpr thetaSlope_diff z (mem_univ _)) (slope_nonzero hz)

private theorem slope_second {z : ℂ} (hz : z ∈ ball 0 spacing) :
    deriv (logDeriv thetaSlope) z = -periods.weierstrassPExcept 0 z := by
  by_cases hn : z = 0
  · subst z
    have h := correction_at_origin
    rw [thetaCorrection,if_pos (show (0:ℂ) ∈ lattice from ⟨0,0,by simp⟩)] at h
    change deriv (logDeriv thetaSlope) 0+periods.weierstrassPExcept 0 0-1/(0:ℂ)^2 = 0 at h
    simp only [zero_pow (by decide : 2 ≠ 0),div_zero,sub_zero] at h
    linear_combination h
  · have hs := split_logDeriv_second completed_diff ((completed_zero 0).mpr ⟨0,0,by simp⟩) hn (slope_nonzero hz)
    have he := second_logDeriv_completed (off_site hz hn)
    have hw := periods.weierstrassPExcept_add (0:periods.lattice) z
    simp only [sub_zero,ZeroMemClass.coe_zero,zero_pow (by decide : 2 ≠ 0),div_zero] at hs hw
    change deriv (logDeriv completedTheta) z = -1/z^2+deriv (logDeriv thetaSlope) z at hs
    linear_combination -hs + he + hw

private theorem primitive_coefficients {K : ℂ → ℂ} (h0 : K 0 = 0)
    (hK : ∀ w ∈ ball 0 spacing, HasDerivAt K (-logDeriv thetaSlope w) w) (z : ℂ) (n : ℕ) :
    ((n.factorial:ℂ)⁻¹ • (z-0)^n • iteratedDeriv n K 0) = harmonicSum n/(n:ℂ)*z^n := by
  have hz : (0:ℂ) ∈ ball 0 spacing := mem_ball_self spacing_pos
  have hdd : deriv (deriv K) =ᶠ[𝓝 0] periods.weierstrassPExcept 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have h₁ : deriv K =ᶠ[𝓝 w] (fun t => -logDeriv thetaSlope t) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      exact (hK t ht).deriv
    have he : deriv (fun t => -logDeriv thetaSlope t) w = -deriv (logDeriv thetaSlope) w := by
      simpa only [Pi.neg_def] using ((slope_log_analytic hw).differentiableAt.hasDerivAt.neg).deriv
    rw [h₁.deriv_eq,he,slope_second hw,neg_neg]
  rcases n with _ | n
  · simp [h0]
  rcases n with _ | n
  · simp [iteratedDeriv_one,(hK 0 hz).deriv,logDeriv_thetaSlope_zero,harmonicSum_vanishes (k:=1) (by decide)]
  rw [iteratedDeriv_succ',iteratedDeriv_succ',hdd.iteratedDeriv_eq n,periods.iteratedDeriv_weierstrassPExcept_self]
  cases n with
  | zero =>
    have he := periods.weierstrassPExcept_def (0:periods.lattice) 0
    simp at he
    simp [he,harmonicSum_vanishes (k:=2) (by decide)]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,periods.sumInvPow_zero,periods_G,smul_eq_mul,sub_zero]
    rw [Nat.factorial_succ (n+2),Nat.cast_mul]
    have hf : (((n+2).factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hn : ((n+2+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+2)
    field_simp
    <;> ring

private theorem slope_log_norm : -Real.log ‖thetaSlope 0‖ = etaConstant := by
  have hd := thetaRatio_hasDerivAt.mul (show DifferentiableAt ℂ (fun w : ℂ => exp ((Real.pi:ℂ)*w^2/2)) 0 by fun_prop).hasDerivAt
  have hs : thetaSlope 0 = ((2*Real.pi/spacing:ℝ):ℂ)*ModularForm.eta tau^2 := by
    change dslope completedTheta 0 0 = _
    rw [dslope_same]
    change deriv (fun w => thetaRatio w*exp ((Real.pi:ℂ)*w^2/2)) 0 = _
    simpa [Pi.mul_def,show thetaRatio 0 = 0 by simp [thetaRatio]] using hd.deriv
  have he := ModularForm.eta_ne_zero (show 0 < tau.im by dsimp [tau]; positivity)
  have hp : 0 < 2*Real.pi/spacing := by positivity [spacing_pos]
  rw [hs,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Real.log_mul hp.ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr he)),Real.log_pow,etaConstant]
  ring

/-- The convergent harmonic expansion of the physical triangular Green function throughout
its first pole-free disk, with coefficients defined by the lattice sums. -/
theorem thetaPotential_harmonic_series {z : ℂ} (hz : z ∈ ball 0 spacing) (hn : z ≠ 0) :
    HasSum (fun n : ℕ => (harmonicSum n/(n:ℂ)*z^n).re)
      (thetaPotential z-etaConstant+Real.log ‖z‖-Real.pi*‖z‖^2/2) := by
  have dh : DifferentiableOn ℂ (fun w => -logDeriv thetaSlope w) (ball 0 spacing) :=
    fun w hw => (slope_log_analytic hw).differentiableAt.neg.differentiableWithinAt
  obtain ⟨K,h0,hK⟩ := dh.isExactOn_ball.with_val_at 0 0
  have dk : DifferentiableOn ℂ K (ball 0 spacing) := fun w hw => (hK w hw).differentiableAt.differentiableWithinAt
  have ht := Complex.hasSum_taylorSeries_on_ball dk hz
  simp_rw [primitive_coefficients h0 hK z] at ht
  have hex (w : ℂ) (hw : w ∈ ball 0 spacing) : HasDerivAt (fun t => exp (-K t))
      (exp (-K w)*logDeriv thetaSlope w) w := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-K w)).comp w (hK w hw).neg
  have de : DifferentiableOn ℂ (fun t => exp (-K t)) (ball 0 spacing) :=
    fun w hw => (hex w hw).differentiableAt.differentiableWithinAt
  obtain ⟨c,_,hc⟩ := (logDeriv_eqOn_iff (f:=thetaSlope) (g:=fun w => exp (-K w))
    thetaSlope_diff.differentiableOn de isOpen_ball (convex_ball (0:ℂ) spacing).isPreconnected
    (fun _ _ => exp_ne_zero _) (fun _ hw => slope_nonzero hw)).mp (by
      intro w hw
      rw [logDeriv_apply (fun t => exp (-K t)),(hex w hw).deriv]
      field_simp)
  have hc₀ : thetaSlope 0 = c := by simpa [h0,smul_eq_mul] using hc (mem_ball_self spacing_pos)
  have hcz : thetaSlope z = thetaSlope 0*exp (-K z) := by simpa [hc₀,smul_eq_mul] using hc hz
  have hlog := log_completed (off_site hz hn)
  rw [patchedPotential,if_neg (off_site hz hn),← thetaSlope_factor,hcz,norm_mul,norm_mul,norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr hn) (mul_ne_zero (norm_ne_zero_iff.mpr thetaSlope_zero_ne) (Real.exp_pos _).ne'),
    Real.log_mul (norm_ne_zero_iff.mpr thetaSlope_zero_ne) (Real.exp_pos _).ne',Real.log_exp,neg_re] at hlog
  convert Complex.reCLM.hasSum ht using 1
  · rfl
  · change _ = (K z).re
    linarith [slope_log_norm]

open Sector in
/-- On each ray only multiples of six survive, with the same real coefficients as the trial. -/
theorem thetaPotential_on_ray {r : ℝ} (hr : 0 < r) (hR : r < spacing) (t : ℝ) :
    thetaPotential ((r:ℂ)*exp ((t:ℂ)*I)) = etaConstant-Real.log r+Real.pi*r^2/2+
      ∑' k : ℕ, latticeHarmonic (6*(k+1))*r^(6*(k+1))*Real.cos ((6*(k+1):ℕ)*t) := by
  let z : ℂ := (r:ℂ)*exp ((t:ℂ)*I)
  have hn : ‖z‖ = r := by simp [z,norm_exp,Complex.mul_re,abs_of_pos hr]
  have hz : z ∈ ball 0 spacing := by simpa [mem_ball_iff_norm,hn] using hR
  have hzn : z ≠ 0 := norm_pos_iff.mp (hn ▸ hr)
  let ix (k : ℕ) := 6*(k+1)
  have hi : Function.Injective ix := by intro a b h; dsimp [ix] at h; omega
  have ho (n : ℕ) (h : n ∉ Set.range ix) : (harmonicSum n/(n:ℂ)*z^n).re = 0 := by
    by_cases he : n = 0
    · simp [he]
    have hd : ¬ 6 ∣ n := by
      rintro ⟨m,rfl⟩
      apply h
      exact ⟨m-1,by dsimp [ix]; omega⟩
    simp [harmonicSum_vanishes hd]
  have h := (hi.hasSum_iff ho).mpr (thetaPotential_harmonic_series hz hzn)
  have hx (n : ℕ) : (harmonicSum n/(n:ℂ)*z^n).re = latticeHarmonic n*r^n*Real.cos ((n:ℝ)*t) := by
    have hh : harmonicSum n/(n:ℂ) = (latticeHarmonic n:ℂ) := by
      change _ = (( (harmonicSum n).re/(n:ℝ):ℝ):ℂ)
      rw [Complex.ofReal_div,Complex.conj_eq_iff_re.mp (harmonicSum_real n),Complex.ofReal_natCast]
    rw [hh,show z^n = (r^n:ℝ)*exp (((n:ℝ)*t:ℝ)*I) by
      dsimp [z]; rw [mul_pow,← Complex.exp_nat_mul]; push_cast; ring_nf]
    rw [← mul_assoc,← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.exp_re]
    simp [Complex.mul_re,Complex.mul_im]
  have h' := h.tsum_eq
  change (∑' k : ℕ, (harmonicSum (ix k)/((ix k):ℂ)*z^(ix k)).re) = _ at h'
  simp_rw [hx] at h'
  rw [hn] at h'
  change thetaPotential z = _
  dsimp [ix] at h'
  linarith

end SphericalLogEnergy.Triangular
