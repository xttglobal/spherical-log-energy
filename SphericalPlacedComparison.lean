/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPlacedLipschitz

noncomputable section
open MeasureTheory Set Filter Metric Real Finset
open scoped Topology InnerProductSpace NNReal
namespace SphericalLogEnergy
open Sector

private theorem pole_curve_gradient (x y : Point) (hy : y ≠ x) :
    IsCurveGradientAt (fun v => -log (dist v x)) (poleGradient x) y := by
  intro γ r v he hc hd
  subst_vars
  have hv : ⟪v,(γ r:Space)⟫_ℝ=0 := by
    have hh := hd.norm_sq
    simp_rw [show ∀ t, ‖(γ t:Space)‖^2=1 from fun _ => by simp [norm_eq_of_mem_sphere]] at hh
    have he := hh.unique (hasDerivAt_const r 1)
    rw [real_inner_comm]
    linarith
  have hh : HasDerivAt (fun t => dist (γ t) x^2) (-2*⟪v,(x:Space)⟫_ℝ) r := by
    simp_rw [spherical_chord_sq]
    simpa [Function.comp_def,neg_mul] using ((hd.inner ℝ (hasDerivAt_const r (x:Space))).const_mul 2).const_sub 2
  have hpos := dist_pos.mpr hy
  have he := ((hh.log (pow_ne_zero _ hpos.ne')).neg.div_const 2)
  simp_rw [Real.log_pow] at he
  apply (he.congr_of_eventuallyEq (.of_forall fun t => by dsimp; ring)).congr_deriv
  rw [poleGradient,real_inner_smul_right,inner_sub_right,real_inner_smul_right,hv]
  field_simp
  <;> ring

private theorem pole_tangent (x y : Point) : ⟪poleGradient x y,(y:Space)⟫_ℝ=0 := by
  rw [poleGradient,real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,real_inner_comm (x:Space) (y:Space)]
  ring

theorem placed_gradient_ae {N : ℕ} (p : Point) (hN : 0<N) (X : Configuration N)
    {G : Point → Space} {s : Set Point} (ha : ∀ᵐ y ∂sphereArea p, y ∈ s)
    (h : ∀ y ∈ s, IsCurveGradientAt (placedCorrection hN X) G y) :
    ∀ᵐ y ∂sphereArea p, IsCurveGradientAt (placedTrial hN X) (trialGradient X G) y := by
  have hne : ∀ᵐ y ∂sphereArea p, ∀ i, y ≠ X i := ae_all_iff.mpr (fun i => sphereArea_ae_ne p (X i))
  filter_upwards [ha,hne] with y hy hp
  intro γ r v he hc hd
  have hreg := h y hy he hc hd
  have hh := HasDerivAt.fun_sum (u := univ) (fun i _ => pole_curve_gradient (X i) y (hp i) he hc hd)
  have hall := hh.add hreg
  have heq : ∀ᶠ t in 𝓝 r, ∀ i, γ t ≠ X i := Filter.eventually_all.mpr fun i =>
    hc.tendsto.eventually (eventually_ne_nhds (he ▸ hp i))
  apply (hall.congr_of_eventuallyEq (heq.mono fun t ht => (placedTrial_off_poles hN X ht).symm)).congr_deriv
  simp [trialGradient,inner_add_right,inner_sum]

/-- The manuscript's precise finite-part comparison for the actual placed
triangular-sector field. All poles, curve derivatives, and the cap limit are
identified by the physical construction. -/
theorem placed_trial_comparison {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) :
    ∃ (G : Point → Space) (D : ℝ), Measurable G ∧ (∃ B : ℝ, ∀ y, ‖G y‖≤B) ∧
      (∀ y, ⟪trialGradient X G y,(y:Space)⟫_ℝ=0) ∧
      (∀ᵐ y ∂sphereArea p, IsCurveGradientAt (placedTrial hN X) (trialGradient X G) y) ∧
      Tendsto (geodesicExcisedEnergy p X G) (𝓝[>] 0) (𝓝 D) ∧
      orderedEnergy X - background*(N:ℝ)^2 =
        2*N*(coreShift-log (densityScale N)) -(N:ℝ)/(2*π)*(∫ y, placedTrial hN X y ∂sphereArea p)
          - D + dirichletIntegral p G ∧
      2*N*(coreShift-log (densityScale N)) -(N:ℝ)/(2*π)*(∫ y, placedTrial hN X y ∂sphereArea p)
          - D ≤ orderedEnergy X - background*(N:ℝ)^2 := by
  obtain ⟨L,hL⟩ := placedCorrection_lipschitz hN hx hs
  obtain ⟨G,hm,hb,ht,s,hsm,ha,hG⟩ := exists_spherical_curve_gradient p hL
  obtain ⟨D,hd,he,hl⟩ := spherical_trial_comparison p hx hL hm hb (curveGradient_meridian p hsm ha hG)
  have heq : trialPotential X (placedCorrection hN X) =ᵐ[sphereArea p] placedTrial hN X :=
    (ae_all_iff.mpr (fun i => sphereArea_ae_ne p (X i))).mono (fun _ hh => placedTrial_off_poles hN X hh)
  simp_rw [placed_pole_value hN hx] at he hl
  rw [integral_congr_ae heq] at he hl
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he hl
  refine ⟨G,D,hm,hb,?_,placed_gradient_ae p hN X ha hG,geodesic_renormalization p X G hd,?_,?_⟩
  · intro y; simp [trialGradient,inner_add_left,sum_inner,pole_tangent,ht]
  · simpa only [mul_assoc] using he
  · simpa only [mul_assoc] using hl

end SphericalLogEnergy
