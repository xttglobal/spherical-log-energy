/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedAngularPartition
import SphericalStraightSector
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set Real Filter MeasureTheory Metric
open scoped Topology
namespace SphericalLogEnergy

private theorem relative_facet_iff {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R)
    {a : ℂ} (ha : a ∈ S) (hne : (facetParameters (↑S) R a).Nonempty)
    {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) :
    facetUnit a θ ∈ facetDirections S R a ↔ θ ∈ Icc (facetLower (↑S) R a) (facetUpper (↑S) R a) := by
  refine ⟨?_,fun h => (facet_angular_interval hn hR ha hne h).1⟩
  intro hu
  obtain ⟨θ',ht,he⟩ := facetDirections_parametrized hn hR ha hu
  have ht'' := ht
  change arctan (2*sInf (facetParameters (↑S) R a))≤θ' ∧ θ'≤arctan (2*sSup (facetParameters (↑S) R a)) at ht''
  have ht' : θ' ∈ Ioc (-π) π := ⟨by linarith [ht''.1,Real.neg_pi_div_two_lt_arctan (2*sInf (facetParameters (↑S) R a)),Real.pi_pos],
    by linarith [ht''.2,Real.arctan_lt_pi_div_two (2*sSup (facetParameters (↑S) R a)),Real.pi_pos]⟩
  have hna : (‖a‖⁻¹ • a) ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hn a ha))) (hn a ha)
  have hunit : meridianUnit θ'=meridianUnit θ := mul_left_cancel₀ hna he
  have heq := congrArg Complex.arg hunit
  rw [show (meridianUnit θ').arg=θ' from by simpa only [meridianUnit,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I ht',show (meridianUnit θ).arg=θ from by simpa only [meridianUnit,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hθ] at heq
  exact heq ▸ ht

/-- Exact angle integration including facets that cross the global longitude
seam. The formulation also handles singular integrands supported on a facet. -/
theorem facet_angular_integral {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R)
    {a : ℂ} (ha : a ∈ S) (hne : (facetParameters (↑S) R a).Nonempty) (F : ℂ → ℝ) :
    (∫ θ in (-π)..π, (facetDirections S R a).indicator F (meridianUnit θ)) =
      ∫ θ in facetLower (↑S) R a..facetUpper (↑S) R a, F (facetUnit a θ) := by
  let f (θ : ℝ) := (facetDirections S R a).indicator F (meridianUnit θ)
  let l := facetLower (↑S) R a
  let u := facetUpper (↑S) R a
  have hp : Function.Periodic f (2*π) := fun θ => by simp only [f,meridianUnit,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hπ : -π≤π := by linarith [Real.pi_pos]
  have hlu : l≤u := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
    (csInf_le_csSup hne (facetParameters_compact ..).bddBelow (facetParameters_compact ..).bddAbove) (by norm_num))
  have hsub : Icc l u ⊆ Ioc (-π) π := fun x hx => ⟨by
    have h := Real.neg_pi_div_two_lt_arctan (2*sInf (facetParameters (↑S) R a))
    change -(π/2)<l at h
    linarith [hx.1,Real.pi_pos], by
    have h := Real.arctan_lt_pi_div_two (2*sSup (facetParameters (↑S) R a))
    change u<π/2 at h
    linarith [hx.2,Real.pi_pos]⟩
  have shift : (∫ θ in (-π)..π, f θ)=∫ θ in (-π)..π, f (a.arg+θ) := by
    rw [intervalIntegral.integral_comp_add_left]
    have h := hp.intervalIntegral_add_eq (-π) (a.arg+ -π)
    convert h using 2 <;> ring
  change (∫ θ in (-π)..π, f θ)=∫ θ in l..u, F (facetUnit a θ)
  rw [shift,intervalIntegral.integral_of_le hπ,intervalIntegral.integral_of_le hlu]
  calc
    _ = ∫ θ in Ioc (-π) π, (Icc l u).indicator (fun θ => F (facetUnit a θ)) θ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro θ hθ
      by_cases h : θ ∈ Icc l u
      · have h' := (relative_facet_iff hn hR ha hne hθ).mpr h
        simp [f,←facetUnit_angle (hn a ha),h,h']
      · have h' : facetUnit a θ ∉ facetDirections S R a := fun hmem => h ((relative_facet_iff hn hR ha hne hθ).mp hmem)
        simp [f,←facetUnit_angle (hn a ha),h,h']
    _ = _ := by rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hsub,integral_Icc_eq_integral_Ioc]

theorem straight_sector_angle {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R)
    {a : ℂ} (ha : a ∈ S) (hne : (facetParameters (↑S) R a).Nonempty) :
    (∫ θ in (-π)..π, (facetDirections S R a).indicator (fun _ => (1:ℝ)) (meridianUnit θ)) = 2*facetWidth (↑S) R a := by
  rw [facet_angular_integral hn hR ha hne,intervalIntegral.integral_const]
  simp [facetWidth]; ring

end SphericalLogEnergy
