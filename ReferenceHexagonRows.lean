/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceConstant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace SphericalLogEnergy.Triangular
open Real MeasureTheory Set

/-- Coordinates in units of the horizontal period and the separation of successive rows. -/
def referencePoint (x y : ℝ) : ℂ := ⟨spacing*x,spacing*tau.im*y⟩
def referenceRow (y x : ℝ) := thetaPotential (referencePoint x y)
def referencePeriodMean (y : ℝ) := ∫ x in (0:ℝ)..1,referenceRow y x

private theorem spacing_pos : 0<spacing := by unfold spacing; positivity
private theorem tau_im_pos : 0<tau.im := by change 0<sqrt 3/2; positivity

theorem referenceRow_periodic (y : ℝ) : Function.Periodic (referenceRow y) 1 := by
  intro x
  apply (congrArg thetaPotential (show referencePoint (x+1) y=referencePoint x y+(spacing:ℂ) by
    apply Complex.ext <;> simp [referencePoint] <;> ring)).trans
  exact thetaPotential_periodic _

private theorem referencePoint_lattice_height {x y : ℝ} (h : referencePoint x y ∈ lattice) :
    ∃ m : ℤ, y=m := by
  obtain ⟨k,m,hm⟩ := h
  have h' := congrArg Complex.im hm
  simp only [referencePoint,Complex.im_ofReal_mul,Complex.add_im,Complex.intCast_im,zero_add,Complex.mul_im,
    Complex.intCast_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at h'
  refine ⟨m,mul_left_cancel₀ (mul_pos spacing_pos tau_im_pos).ne' ?_⟩
  convert h' using 1 <;> ring

theorem referenceRow_continuous {y : ℝ} (hy : ∀ k : ℤ, y ≠ k) : Continuous (referenceRow y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hn : thetaRatio (referencePoint x y) ≠ 0 := by
    intro h
    obtain ⟨m,hm⟩ := referencePoint_lattice_height ((thetaRatio_zero_iff _).mp h)
    exact hy m hm
  have hc : Continuous (fun x => referencePoint x y) := by
    have he (x : ℝ) : referencePoint x y=((spacing*x:ℝ):ℂ)+((spacing*tau.im*y:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [referencePoint]
    simp_rw [he]
    exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).add continuous_const
  unfold referenceRow thetaPotential
  apply ContinuousAt.add
  · exact (((thetaRatio_differentiable.continuous.comp hc).continuousAt.norm.log (norm_ne_zero_iff.mpr hn)).neg)
  · fun_prop

theorem referenceRow_translate {y : ℝ} (hy : ∀ k : ℤ, y ≠ k) (x : ℝ) :
    referenceRow (y+1) (x+1/2)=referenceRow y x := by
  have he : referencePoint (x+1/2) (y+1)=referencePoint x y+(spacing:ℂ)*tau := by
    apply Complex.ext <;> simp [referencePoint,tau,Complex.mul_re,Complex.mul_im] <;> ring
  rw [referenceRow,referenceRow,he]
  apply thetaPotential_shift_tau
  intro hz
  obtain ⟨m,hm⟩ := referencePoint_lattice_height ((thetaRatio_zero_iff _).mp hz)
  exact hy m hm

private theorem referencePeriodMean_row (y : ℝ) :
    referencePeriodMean y=(2*π)⁻¹*(∫ t in (0:ℝ)..2*π,thetaPotential (cellPoint t (tau.im*y))) := by
  let f (t : ℝ) := thetaPotential (cellPoint t (tau.im*y))
  have he (x : ℝ) : referenceRow y x=f ((2*π)*x) := by
    apply congrArg thetaPotential
    apply Complex.ext <;> simp [referencePoint,cellPoint] <;> field_simp [pi_ne_zero] <;> ring
  simp only [referencePeriodMean,he]
  rw [intervalIntegral.integral_comp_mul_left (f:=f) (by positivity : 2*π≠0),mul_zero,mul_one,smul_eq_mul]

theorem referencePeriodMean_zero : (∫ y in (0:ℝ)..1,referencePeriodMean y)=0 := by
  let f (v : ℝ) := (2*π)⁻¹*(∫ t in (0:ℝ)..2*π,thetaPotential (cellPoint t v))
  have h : tau.im*(∫ y in (0:ℝ)..1,f (tau.im*y))=0 := by
    rw [←smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]
    exact thetaPotential_mean
  simp_rw [referencePeriodMean_row]
  exact (mul_eq_zero.mp h).resolve_left tau_im_pos.ne'

/-- At each height of the upper cap the corresponding lower cap, translated one
lattice row upwards, occupies exactly the complement of the upper cap. -/
theorem reference_cap_pair {y : ℝ} (hy : y∈Icc (1/3:ℝ) (2/3)) :
    let b := 1-3*y/2
    let c := 1/2-b
    (∫ x in -b..b,referenceRow y x)+(∫ x in -c..c,referenceRow (y-1) x)=referencePeriodMean y := by
  let b := 1-3*y/2
  let c := 1/2-b
  have hp : ∀ k : ℤ, y≠k := by
    intro k he
    have h : (0:ℝ)<(k:ℝ) := by linarith [hy.1]
    have h' : (k:ℝ)<1 := by linarith [hy.2]
    have a : (0:ℤ)<k := by exact_mod_cast h
    have a' : k<(1:ℤ) := by exact_mod_cast h'
    omega
  have hn : ∀ k : ℤ, y-1≠k := by
    intro k he
    apply hp (k+1)
    push_cast
    linarith
  have hh (x : ℝ) : referenceRow (y-1) x=referenceRow y (x+1/2) := by
    simpa only [sub_add_cancel] using (referenceRow_translate hn x).symm
  change (∫ x in -b..b,referenceRow y x)+(∫ x in -c..c,referenceRow (y-1) x)=_
  simp_rw [hh]
  rw [intervalIntegral.integral_comp_add_right]
  rw [show -c+1/2=b by dsimp [c]; ring,show c+1/2=-b+1 by dsimp [c]; ring]
  rw [intervalIntegral.integral_add_adjacent_intervals ((referenceRow_continuous hp).intervalIntegrable ..)
    ((referenceRow_continuous hp).intervalIntegrable ..)]
  simpa [referencePeriodMean] using (referenceRow_periodic y).intervalIntegral_add_eq (-b) 0

end SphericalLogEnergy.Triangular
