/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPhysicalRays
import SphericalPlacedCellAction

noncomputable section
open Filter Real MeasureTheory Set
open scoped Classical Topology InnerProductSpace
namespace SphericalLogEnergy
open Sector

theorem polar_dirichlet_integrable (p q : Point) {U : Set Point} (hU : MeasurableSet U)
    {f : Point → ℝ} {G : Point → Space} (hm : Measurable G)
    (hh : ∀ᵐ y ∂sphereArea p, IsCurveGradientAt f G y) (ht : ∀ y, ⟪G y,(y:Space)⟫_ℝ=0)
    (hi : IntegrableOn (fun y => ‖G y‖^2) U (sphereArea p)) :
    IntegrableOn (fun t : ℝ × ℝ => if polarChart q t.1 t.2 ∈ U then t.1*polarDirichletDensity q f t else 0) polarDomain := by
  let F (t : ℝ × ℝ) := if polarChart q t.1 t.2 ∈ U then t.1*polarDirichletDensity q f t else 0
  let H := U.indicator (fun y => ‖G y‖^2)
  have hmH : Measurable H := (hm.norm.pow_const 2).indicator hU
  have hH := sphere_polar_integrable p q hmH ((integrable_indicator_iff hU).mpr hi)
  have hF : IntegrableOn F polarDomain := by
    apply hH.congr
    filter_upwards [sphere_polar_ae (P := IsCurveGradientAt f G) p q hh,
      ae_restrict_mem (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo)] with t h hmem
    by_cases hu : polarChart q t.1 t.2∈U
    · have h₀ := polar_gradient_identity q (show 0<t.1 from hmem.1).ne' h (ht _)
      change t.1*(chartAreaDensity (t.1 • meridianUnit t.2)*H (polarChart q t.1 t.2))= (if polarChart q t.1 t.2∈U then t.1*polarDirichletDensity q f t else 0)
      rw [if_pos hu]
      exact congrArg (fun x => t.1*x) (show chartAreaDensity (t.1 • meridianUnit t.2)*H (polarChart q t.1 t.2)=polarDirichletDensity q f t by
        rw [show H (polarChart q t.1 t.2)=‖G (polarChart q t.1 t.2)‖^2 from indicator_of_mem hu _]; exact h₀)
    · simp [H,F,hu]
  exact hF

theorem polar_dirichlet_fubini (p q : Point) {U : Set Point} (hU : MeasurableSet U)
    {f : Point → ℝ} {G : Point → Space} (hm : Measurable G)
    (hh : ∀ᵐ y ∂sphereArea p, IsCurveGradientAt f G y) (ht : ∀ y, ⟪G y,(y:Space)⟫_ℝ=0)
    (hi : IntegrableOn (fun y => ‖G y‖^2) U (sphereArea p)) :
    (∫ y in U, ‖G y‖^2 ∂sphereArea p) = ∫ θ in Ioo (-π) π, ∫ s in Ioi (0:ℝ),
      if polarChart q s θ∈U then s*polarDirichletDensity q f (s,θ) else 0 := by
  let F (t : ℝ × ℝ) := if polarChart q t.1 t.2 ∈ U then t.1*polarDirichletDensity q f t else 0
  have hF : IntegrableOn F polarDomain := polar_dirichlet_integrable p q hU hm hh ht hi
  rw [spherical_polar_dirichlet p q hU hm hh ht,Measure.volume_eq_prod,←setIntegral_prod_swap (μ := volume) (ν := volume)
    (Ioi (0:ℝ)) (Ioo (-π) π) F]
  apply setIntegral_prod
  rw [IntegrableOn,←Measure.prod_restrict]
  apply (integrable_swap_iff (f := F)).mpr
  rwa [Measure.prod_restrict,←Measure.volume_eq_prod]

def gnomonicRayDirichlet (ρ : ℝ) (S : Finset ℂ) (θ r : ℝ) :=
  physicalDirichletDensity ρ r (deriv (angularField S θ) r) (deriv (fun v => angularField S v r) θ)

theorem cell_cut_condition {N : ℕ} (X : Configuration N) (i : Fin N) {s θ ε : ℝ} (hs₀ : 0≤s) (hε : ε∈Ico 0 π)
    (hv : polarChart (-(X i)) s θ∈voronoiCell X i) :
    polarChart (-(X i)) s θ∈cellCut X i ε ↔ tan (ε/2)≤s := by
  have h := (geodesicExterior_on_cell X hv ⟨hε.1,hε.2.le⟩).symm.trans (geodesic_cut_on_ray X i hv hε)
  simpa only [cellCut,mem_inter_iff,mem_setOf_eq,hv,true_and,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs₀,norm_meridianUnit,mul_one] using h

theorem ray_dirichlet_transfer {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) (θ ε : ℝ) (hε : ε∈Ico 0 π) (hδ : 0≤tan (ε/2))
    (hU : tan (ε/2)<chartExit (densityScale N) (siteSet X i (densityScale N)) θ) :
    (∫ s in Ioi (0:ℝ), if polarChart (-(X i)) s θ∈cellCut X i ε then s*polarDirichletDensity (-(X i)) (placedTrial hN X) (s,θ) else 0)/(2*π) =
      ∫ r in ((densityScale N)*tan ε)..angularExit (siteSet X i (densityScale N)) θ,
        gnomonicRayDirichlet (densityScale N) (siteSet X i (densityScale N)) θ r := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  let U := chartExit ρ S θ
  let δ := tan (ε/2)
  let q := -(X i)
  let f := placedTrial hN X
  let F (s : ℝ) := s*polarDirichletDensity q f (s,θ)
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  obtain ⟨hUU,hEU⟩ := chartExit_spec hρ S θ
  have hpart : (∫ s in Ioi (0:ℝ), if polarChart q s θ∈cellCut X i ε then F s else 0)=∫ s in δ..U, F s := by
    calc
      _ = ∫ s in Ioi (0:ℝ), (Ioc δ U).indicator F s := by
        apply setIntegral_congr_ae measurableSet_Ioi
        filter_upwards [volume.ae_ne δ] with s hne hsp
        have hp : 0<s := hsp
        by_cases hv : polarChart q s θ∈voronoiCell X i
        · have hcut := cell_cut_condition X i hp.le hε hv
          by_cases hc : polarChart q s θ∈sphericalClip (X i) ρ clipRadius
          · have hsu := (clipped_cell_ray_iff hN hs i hp.le θ).mp ⟨hv,hc⟩
            by_cases hd : δ≤s
            · rw [if_pos (hcut.mpr hd),indicator_of_mem (show s∈Ioc δ U from ⟨lt_of_le_of_ne hd hne.symm,hsu⟩)]
            · rw [if_neg (fun h => hd (hcut.mp h)),indicator_of_notMem (fun h => hd h.1.le)]
          · have hsU : s∉Ioc δ U := fun h => hc ((clipped_cell_ray_iff hN hs i hp.le θ).mpr h.2).2
            obtain ⟨hr,ht⟩ := placed_exterior_polar_derivatives hN X i s θ hv hc
            rw [indicator_of_notMem hsU]
            have hz : F s=0 := by simp [F,polarDirichletDensity,f,q,hr,ht]
            simp [hz]
        · have hsU : s∉Ioc δ U := fun h => hv ((clipped_cell_ray_iff hN hs i hp.le θ).mpr h.2).1
          rw [if_neg (fun h => hv h.1),indicator_of_notMem hsU]
      _ = _ := by rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,Ioc_inter_Ioi,sup_eq_left.mpr hδ,intervalIntegral.integral_of_le hU.le]
  rw [hpart,←intervalIntegral.integral_div]
  have he := gnomonic_radial_integral hρ hδ hU.le hUU.2 (gnomonicRayDirichlet ρ S θ)
  rw [show gnomonicRadius ρ δ=ρ*tan ε from gnomonic_cutoff ρ ε,hEU] at he
  apply Eq.trans _ he
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne U] with s hsU hr
  have hmem : s∈Ioc δ U := by simpa only [uIoc_of_le (show δ<U from hU).le] using hr
  have hp := hδ.trans_lt hmem.1
  have hl := lt_of_le_of_ne hmem.2 hsU
  obtain ⟨h₁,h₂⟩ := angular_field_derivatives hN hx hs i hp hl
  have hg := gnomonic_dirichlet_density hρ ⟨hp,hl.trans hUU.2⟩ (deriv (angularField S θ) (gnomonicRadius ρ s))
    (deriv (fun t => angularField S t (gnomonicRadius ρ s)) θ)
  unfold F polarDirichletDensity
  dsimp only
  rw [h₁,h₂,hg]
  unfold gnomonicRayDirichlet physicalDirichletDensity
  ring

end SphericalLogEnergy
