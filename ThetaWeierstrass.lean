/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThetaLogDerivative
import Equianharmonic

noncomputable section
namespace SphericalLogEnergy.Triangular
open Complex Set Filter Topology Function MeasureTheory

private def multiplier (f : ℂ → ℂ) (p : ℂ) : Prop :=
  ∃ c a : ℂ, c ≠ 0 ∧ ∀ z, f (z+p) = c*exp (a*z)*f z

private theorem completed_multiplier {p : ℂ} (hp : multiplier thetaRatio p) :
    multiplier completedTheta p := by
  obtain ⟨c,a,hc,h⟩ := hp
  refine ⟨c*exp ((Real.pi:ℂ)*p^2/2),a+Real.pi*p,mul_ne_zero hc (exp_ne_zero _),?_⟩
  intro z
  unfold completedTheta
  rw [h,show (Real.pi:ℂ)*(z+p)^2/2 = (Real.pi:ℂ)*z^2/2+
    (Real.pi:ℂ)*p*z+(Real.pi:ℂ)*p^2/2 by ring,exp_add,exp_add,add_mul,exp_add]
  ring

private theorem real_multiplier : multiplier completedTheta (spacing:ℂ) := by
  apply completed_multiplier
  exact ⟨-1,0,by norm_num,fun z => by simpa using thetaRatio_shift_real z⟩

private theorem tau_multiplier : multiplier completedTheta ((spacing:ℂ)*tau) := by
  apply completed_multiplier
  refine ⟨-exp (-((Real.pi:ℂ)*tau*I)),-2*((Real.pi/spacing:ℝ):ℂ)*I,by simp,?_⟩
  intro z
  have h := thetaRatio_shift_tau z
  change thetaRatio (z+(spacing:ℂ)*tau) =
    -exp (-((Real.pi:ℂ)*tau*I))*(exp (2*((((Real.pi/spacing:ℝ):ℂ)*z)*I)))⁻¹*thetaRatio z at h
  rw [h,← exp_neg,show -(2*((((Real.pi/spacing:ℝ):ℂ)*z)*I)) =
    -2*((Real.pi/spacing:ℝ):ℂ)*I*z by ring]

private theorem logDeriv_shift {f : ℂ → ℂ} (df : Differentiable ℂ f) {p c a : ℂ}
    (hc : c ≠ 0) (h : ∀ z, f (z+p) = c*exp (a*z)*f z) (z : ℂ) (hz : f z ≠ 0) :
    logDeriv f (z+p) = a+logDeriv f z := by
  let g (w : ℂ) := c*exp (a*w)
  have hg : HasDerivAt g (a*g z) z := by
    convert (((Complex.hasDerivAt_exp (a*z)).comp z ((hasDerivAt_id z).const_mul a)).const_mul c) using 1 <;>
      first | rfl | (dsimp [g]; ring)
  have he : (fun w : ℂ => f (w+p)) = fun w => g w*f w := funext h
  have hd := congrArg (fun (F : ℂ → ℂ) => deriv F z) he
  change deriv (fun w => f (w+p)) z = deriv (fun w => g w*f w) z at hd
  have hprod : deriv (fun w => g w*f w) z = (a*g z)*f z+g z*deriv f z := by
    simpa only [Pi.mul_def] using (hg.mul (df z).hasDerivAt).deriv
  rw [deriv_comp_add_const,hprod] at hd
  rw [logDeriv_apply,logDeriv_apply,hd,h]
  dsimp [g]
  field_simp [hc,hz,exp_ne_zero]
  <;> ring

private theorem correction_period {p : ℂ} (hp : p ∈ periods.lattice)
    (hm : multiplier completedTheta p) : Periodic thetaCorrection p := by
  obtain ⟨c,a,hc,h⟩ := hm
  have con : Continuous thetaCorrection := continuous_iff_continuousAt.mpr
    (fun z => (analyticAt_thetaCorrection z).continuousAt)
  have he : (fun z => thetaCorrection (z+p)) =ᵐ[volume] thetaCorrection := by
    have h₁ : ∀ᵐ z : ℂ, z ∉ lattice := compl_mem_ae_iff.mpr (lattice_countable.measure_zero _)
    have h₂ : ∀ᵐ z : ℂ, z+p ∉ lattice :=
      compl_mem_ae_iff.mpr ((lattice_countable.preimage (add_left_injective p)).measure_zero _)
    filter_upwards [h₁,h₂] with z hz hzp
    have hne := (completed_zero z).not.mpr hz
    have hs : (fun t => logDeriv completedTheta (t+p)) =ᶠ[𝓝 z] (fun t => a+logDeriv completedTheta t) := by
      filter_upwards [(completed_diff z).continuousAt.eventually_ne hne] with t ht
      exact logDeriv_shift completed_diff hc h t ht
    have ha := analyticAt_logDeriv (Complex.analyticOnNhd_univ_iff_differentiable.mpr completed_diff z (mem_univ _)) hne
    rw [thetaCorrection,if_neg hzp,thetaCorrection,if_neg hz,← deriv_comp_add_const,
      hs.deriv_eq,(ha.differentiableAt.hasDerivAt.const_add a).deriv,periods.weierstrassP_add_coe z ⟨p,hp⟩]
  exact congrFun (Measure.eq_of_ae_eq (μ:=volume) he (con.comp (continuous_id.add continuous_const)) con)

private theorem correction_constant (z : ℂ) : thetaCorrection z = thetaCorrection 0 := by
  have df : Differentiable ℂ thetaCorrection := fun w => (analyticAt_thetaCorrection w).differentiableAt
  apply df.apply_eq_apply_of_bounded _ z 0
  apply (IsZLattice.isCompact_range_of_periodic periods.lattice thetaCorrection df.continuous ?_).isBounded
  intro w p hp
  obtain ⟨i,j,h⟩ := PeriodPair.mem_lattice.mp hp
  have hr := correction_period periods.ω₁_mem_lattice real_multiplier
  have ht := correction_period periods.ω₂_mem_lattice tau_multiplier
  have hper := (hr.zsmul i).add_period (ht.zsmul j)
  rw [← h]
  simpa [zsmul_eq_mul] using hper w

def thetaSlope := dslope completedTheta 0

theorem thetaSlope_diff : Differentiable ℂ thetaSlope :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c:=0) univ_mem).mpr completed_diff.differentiableOn)

theorem thetaSlope_zero_ne : thetaSlope 0 ≠ 0 := by
  have hz : (0:ℂ) ∈ lattice := ⟨0,0,by simp⟩
  simpa [thetaSlope] using completed_simple hz

theorem thetaSlope_factor (w : ℂ) : w*thetaSlope w = completedTheta w := by
  have hz : (0:ℂ) ∈ lattice := ⟨0,0,by simp⟩
  simpa only [sub_zero,(completed_zero _).mpr hz,smul_eq_mul,thetaSlope] using sub_smul_dslope completedTheta 0 w

theorem thetaSlope_rotate (w : ℂ) : thetaSlope (tau*w) = thetaSlope w := by
  have hτ : tau ≠ 0 := by rw [tau_eq]; exact exp_ne_zero _
  by_cases hw : w = 0
  · simp [hw]
  · apply mul_left_cancel₀ (a:=tau*w) (mul_ne_zero hτ hw)
    rw [thetaSlope_factor,completedTheta_rotate,mul_assoc,thetaSlope_factor]

theorem logDeriv_thetaSlope_rotate (z : ℂ) : logDeriv thetaSlope z = logDeriv thetaSlope (tau*z)*tau := by
  have h := logDeriv_comp (f:=thetaSlope) (g:=fun w : ℂ => tau*w) (x:=z) (thetaSlope_diff _) (by fun_prop)
  have hg : deriv (fun w : ℂ => tau*w) z = tau := by simpa using ((hasDerivAt_id z).const_mul tau).deriv
  simpa only [Function.comp_def,thetaSlope_rotate,hg] using h

theorem logDeriv_thetaSlope_zero : logDeriv thetaSlope 0 = 0 := by
  have h := logDeriv_thetaSlope_rotate 0
  rw [mul_zero] at h
  have ht : tau ≠ 1 := by intro he; have H := tau_primitive.pow_eq_one_iff_dvd 1; simp [he] at H
  exact (mul_eq_zero.mp (show logDeriv thetaSlope 0*(tau-1) = 0 by linear_combination -h)).resolve_right (sub_ne_zero.mpr ht)

theorem correction_at_origin : thetaCorrection 0 = 0 := by
  have hz : (0:ℂ) ∈ lattice := ⟨0,0,by simp⟩
  let H := thetaSlope
  have hf : Differentiable ℂ H := thetaSlope_diff
  have hn : H 0 ≠ 0 := thetaSlope_zero_ne
  have he := logDeriv_thetaSlope_rotate
  have ha := analyticAt_logDeriv (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf 0 (mem_univ _)) hn
  have hd : HasDerivAt (fun w : ℂ => logDeriv H (tau*w)*tau)
      (deriv (logDeriv H) 0*tau*tau) 0 := by
    have hc := ((show DifferentiableAt ℂ (logDeriv H) (tau*0) by simpa using ha.differentiableAt).hasDerivAt.comp 0
      ((hasDerivAt_id (0:ℂ)).const_mul tau)).mul_const tau
    simpa [Function.comp_def] using hc
  have heq := ha.differentiableAt.hasDerivAt.unique (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he))
  have hτ₂ : tau^2 ≠ 1 := by
    intro h
    have hh := (tau_primitive.pow_eq_one_iff_dvd 2).mp h
    norm_num at hh
  have hvan : deriv (logDeriv H) 0 = 0 := (mul_eq_zero.mp
    (show deriv (logDeriv H) 0*(tau^2-1) = 0 by linear_combination -heq)).resolve_right (sub_ne_zero.mpr hτ₂)
  rw [thetaCorrection,if_pos hz]
  change deriv (logDeriv H) 0+periods.weierstrassPExcept 0 0-1/(0:ℂ)^2 = 0
  have hw := periods.weierstrassPExcept_def (0 : periods.lattice) 0
  simp only [ZeroMemClass.coe_zero,sub_zero,sub_self,add_zero,periods.weierstrassP_zero] at hw
  simp [hvan,hw]

/-- The second logarithmic derivative after Gaussian completion is minus the
Weierstrass function of the same triangular lattice. -/
theorem second_logDeriv_completed {z : ℂ} (hz : z ∉ lattice) :
    deriv (logDeriv completedTheta) z = -periods.weierstrassP z := by
  have h := (correction_constant z).trans correction_at_origin
  rw [thetaCorrection,if_neg hz] at h
  linear_combination h

end SphericalLogEnergy.Triangular
