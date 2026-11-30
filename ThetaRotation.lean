/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GreenDistribution
import LatticeSymmetry
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace SphericalLogEnergy.Triangular
open Set Filter Topology Function MeasureTheory

private theorem norm_tau : ‖tau‖ = 1 := by
  rw [tau_eq,Complex.norm_exp]
  simp [Complex.mul_re]

private theorem tau_ne_zero : tau ≠ 0 := norm_ne_zero_iff.mp (norm_tau ▸ one_ne_zero)

theorem rotate_lattice (z : ℂ) : tau*z ∈ lattice ↔ z ∈ lattice := by
  constructor
  · rintro ⟨k,m,hm⟩
    let p := rotateSite.symm (k,m)
    refine ⟨p.1,p.2,mul_left_cancel₀ tau_ne_zero ?_⟩
    change tau*z = tau*site p
    rw [← site_rotate]
    simpa [p,site] using hm
  · rintro ⟨k,m,rfl⟩
    exact ⟨(rotateSite (k,m)).1,(rotateSite (k,m)).2,(site_rotate (k,m)).symm⟩

open scoped Classical in
private def ratio (f g : ℂ → ℂ) (z : ℂ) :=
  if g z = 0 then deriv f z / deriv g z else f z / g z

private theorem differentiable_ratio {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hzeros : ∀ z, g z = 0 → f z = 0 ∧ deriv g z ≠ 0) : Differentiable ℂ (ratio f g) := by
  intro z
  by_cases hz : g z = 0
  · obtain ⟨hfz,hgz⟩ := hzeros z hz
    have df := (Complex.differentiableOn_dslope (c:=z) (univ_mem : univ ∈ 𝓝 z)).mpr hf.differentiableOn
    have dg := (Complex.differentiableOn_dslope (c:=z) (univ_mem : univ ∈ 𝓝 z)).mpr hg.differentiableOn
    have hn : dslope g z z ≠ 0 := by simpa using hgz
    apply ((df.differentiableAt univ_mem).div (dg.differentiableAt univ_mem) hn).congr_of_eventuallyEq
    filter_upwards [(dg.differentiableAt univ_mem).continuousAt.eventually_ne hn] with w hw
    by_cases he : w = z
    · subst w
      simp [ratio,hz]
    · have eqf : (w-z)*dslope f z w = f w := by simpa [smul_eq_mul,hfz] using sub_smul_dslope f z w
      have eqg : (w-z)*dslope g z w = g w := by simpa [smul_eq_mul,hz] using sub_smul_dslope g z w
      have hgw : g w ≠ 0 := eqg ▸ mul_ne_zero (sub_ne_zero.mpr he) hw
      rw [ratio,if_neg hgw,← eqf,← eqg]
      change (w-z)*dslope f z w/((w-z)*dslope g z w) = dslope f z w/dslope g z w
      field_simp [sub_ne_zero.mpr he,hw]
  · apply ((hf z).div (hg z) hz).congr_of_eventuallyEq
    filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw
    simp [ratio,hw]

/-- Multiplication by the holomorphic Gaussian leaves a radial quadratic background. -/
def completedTheta (z : ℂ) := thetaRatio z * Complex.exp ((Real.pi:ℂ)*z^2/2)

theorem completed_diff : Differentiable ℂ completedTheta :=
  thetaRatio_differentiable.mul (by fun_prop)

theorem completed_zero (z : ℂ) : completedTheta z = 0 ↔ z ∈ lattice := by
  simp [completedTheta,thetaRatio_zero_iff]

theorem completed_simple {z : ℂ} (hz : z ∈ lattice) : deriv completedTheta z ≠ 0 := by
  have h := (thetaRatio_differentiable z).hasDerivAt.mul
    (show DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((Real.pi:ℂ)*w^2/2)) z by fun_prop).hasDerivAt
  rw [show deriv completedTheta z = _ from h.deriv,(thetaRatio_zero_iff z).mpr hz,zero_mul,add_zero]
  exact mul_ne_zero (thetaRatio_deriv_ne_zero hz) (Complex.exp_ne_zero _)

theorem log_completed {z : ℂ} (hz : z ∉ lattice) :
    Real.log ‖completedTheta z‖ = Real.pi*‖z‖^2/2-patchedPotential z := by
  have bg : Real.pi*(z.im/spacing)^2/tau.im = Real.pi*z.im^2 := by
    rw [div_pow,mul_div_assoc,div_div,area_one,div_one]
  rw [patchedPotential,if_neg hz,thetaPotential,bg,
    completedTheta,norm_mul,Complex.norm_exp,Real.log_mul (norm_ne_zero_iff.mpr ((thetaRatio_zero_iff z).not.mpr hz))
      (Real.exp_pos _).ne',Real.log_exp,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two,Complex.mul_re,Complex.div_ofNat_re]
  <;> ring

private def rotationQuotient := ratio (fun z => completedTheta (tau*z)) completedTheta

private theorem quotient_diff : Differentiable ℂ rotationQuotient := by
  apply differentiable_ratio (completed_diff.comp (show Differentiable ℂ (fun z : ℂ => tau*z) by fun_prop)) completed_diff
  intro z hz
  have h := (completed_zero z).mp hz
  exact ⟨(completed_zero _).mpr ((rotate_lattice z).mpr h),completed_simple h⟩

private theorem norm_quotient {z : ℂ} (hz : z ∉ lattice) : ‖rotationQuotient z‖ =
    Real.exp (patchedPotential z-patchedPotential (tau*z)) := by
  have hr := (rotate_lattice z).not.mpr hz
  have hg := (completed_zero z).not.mpr hz
  have hf := (completed_zero _).not.mpr hr
  rw [rotationQuotient,ratio,if_neg hg,norm_div,← Real.exp_log (norm_pos_iff.mpr hf),
    ← Real.exp_log (norm_pos_iff.mpr hg),← Real.exp_sub,log_completed hr,log_completed hz,norm_mul,norm_tau,one_mul]
  congr 1
  ring

private theorem quotient_const (z : ℂ) : rotationQuotient z = rotationQuotient 0 := by
  have hp (w : ℂ) (hw : w ∈ periods.lattice) :
      (fun y => ‖rotationQuotient (y+w)‖) = (fun y => ‖rotationQuotient y‖) := by
    have hw' : w ∈ lattice := periods_lattice ▸ hw
    apply Measure.eq_of_ae_eq (μ := (volume : Measure ℂ)) ?_
      ((quotient_diff.continuous.comp (continuous_id.add continuous_const)).norm) quotient_diff.continuous.norm
    have h₁ : ∀ᵐ y : ℂ, y ∉ lattice := compl_mem_ae_iff.mpr (lattice_countable.measure_zero _)
    have h₂ : ∀ᵐ y : ℂ, y+w ∉ lattice :=
      compl_mem_ae_iff.mpr ((lattice_countable.preimage (add_left_injective w)).measure_zero _)
    filter_upwards [h₁,h₂] with y hy hyw
    change ‖rotationQuotient (y+w)‖ = ‖rotationQuotient y‖
    rw [norm_quotient hyw,norm_quotient hy,mul_add,patchedPotential_period hw' y,
      patchedPotential_period ((rotate_lattice w).mpr hw') (tau*y)]
  have hc := IsZLattice.isCompact_range_of_periodic periods.lattice _ quotient_diff.continuous.norm
    (fun y w hw => congrFun (hp w hw) y)
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  apply quotient_diff.apply_eq_apply_of_bounded _ z 0
  exact isBounded_iff_forall_norm_le.mpr ⟨C,Set.forall_mem_range.mpr
    (fun y => by simpa using hC _ ⟨y,rfl⟩)⟩

theorem completedTheta_rotate (z : ℂ) : completedTheta (tau*z) = tau*completedTheta z := by
  have h₀ : (0:ℂ) ∈ lattice := ⟨0,0,by simp⟩
  have h' : deriv (fun w => completedTheta (tau*w)) 0 = deriv completedTheta 0*tau := by
    simpa [Function.comp_def] using ((completed_diff (tau*0)).hasDerivAt.comp 0
      ((hasDerivAt_id (0:ℂ)).const_mul tau)).deriv
  have he : rotationQuotient 0 = tau := by
    rw [rotationQuotient,ratio,if_pos ((completed_zero _).mpr h₀),h']
    field_simp [completed_simple h₀]
  by_cases hz : z ∈ lattice
  · simp [(completed_zero _).mpr hz,(completed_zero _).mpr ((rotate_lattice _).mpr hz)]
  · have hg := (completed_zero z).not.mpr hz
    have hh := (quotient_const z).trans he
    rw [rotationQuotient,ratio,if_neg hg] at hh
    exact (div_eq_iff hg).mp hh

theorem thetaPotential_rotate {z : ℂ} (hz : z ∉ lattice) : thetaPotential (tau*z) = thetaPotential z := by
  have hr := (rotate_lattice z).not.mpr hz
  have h := congrArg (fun w : ℂ => Real.log ‖w‖) (completedTheta_rotate z)
  simp only [norm_mul,norm_tau,one_mul,log_completed hz,log_completed hr,patchedPotential,
    if_neg hz,if_neg hr] at h
  linarith

end SphericalLogEnergy.Triangular
