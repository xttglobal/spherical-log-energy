/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalCellSectorAction
import SphericalGnomonicIntegrability
import SphericalEnergy

noncomputable section
open Set Real Filter MeasureTheory Finset
open scoped Topology Classical
namespace SphericalLogEnergy
open Sector

private theorem cutoff_tendsTo {ρ : ℝ} (hρ : 0<ρ) : Tendsto (fun ε : ℝ => ρ*tan ε) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (((continuousAt_tan.mpr (by simp : cos (0:ℝ)≠0)).const_mul ρ).tendsto.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos pi_pos))] with t h₁ h₂
    exact mul_pos hρ (tan_pos_of_pos_of_lt_pi_div_two h₁ h₂)

private theorem meridian_action (S : Finset ℂ) (ρ δ θ : ℝ) :
    directionalAction S ρ δ (meridianUnit θ)=
      -(∫ r in (0:ℝ)..angularExit S θ, physicalMassDensity ρ r (angularField S θ r))-
        (∫ r in δ..angularExit S θ, gnomonicRayDirichlet ρ S θ r)+log δ⁻¹/(2*π)+coreShift/π := by
  simp only [directionalAction,directionDerivative_meridian,angularExit,directionField,angularField,gnomonicRayDirichlet]
  rfl

/-- The actual sector actions bound the ordered logarithmic energy from
below after restoring the geodesic scale and paying the summed metric cost. -/
theorem configuration_geodesic_lower {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) :
    (∑ i, cellSectorAction (siteSet X i (densityScale N))) - N*log (densityScale N) -
      (N:ℝ)*(2*π)*rayMetricCost N ≤ orderedEnergy X-background*(N:ℝ)^2 := by
  let ρ := densityScale N
  let S (i : Fin N) := siteSet X i ρ
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  choose M hMp hM using angularField_uniform_apex hN hs
  let δ (ε : ℝ) := ρ*tan ε
  have hδ := cutoff_tendsTo hρ
  have hδsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), δ ε∈Ioc 0 physicalInradius := by
    apply hδ.eventually
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds physicalInradius_pos)] with r hr hR
    exact ⟨hr,(show r<physicalInradius from hR).le⟩
  obtain ⟨D,hD,hl⟩ := placed_gnomonic_comparison p hN hx hs
  let U (ε : ℝ) := ∑ i, innerError coreShift (M i) (δ ε)
  have hU : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    unfold U δ
    simpa only [Finset.sum_const_zero,Function.comp_apply] using (tendsto_finsetSum Finset.univ (fun i _ => (innerError_tendsTo_zero coreShift (M i)).comp hδ))
  have hcost := innerMassCost_tendsTo_zero.comp hδ
  have hlog := radial_cutoff_log hρ
  have hmain := ((tendsto_const_nhds (x := -placedMassSum X)).sub hD).sub ((tendsto_const_nhds (x := (N:ℝ))).mul hlog)
  have hlim := ((hmain.add_const (2*(N:ℝ)*coreShift)).add ((tendsto_const_nhds (x := 2*π)).mul hU)).add
    ((tendsto_const_nhds (x := (N:ℝ)*(2*π))).mul hcost) |>.add_const ((N:ℝ)*(2*π)*rayMetricCost N)
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∑ i,cellSectorAction (S i)) ≤ -placedMassSum X-(gnomonicDirichletSum X (δ ε)-(N:ℝ)*log ε⁻¹)-
        (N:ℝ)*(log (δ ε)-log ε)+2*(N:ℝ)*coreShift+(2*π)*U ε+
        ((N:ℝ)*(2*π))*innerMassCost (δ ε)+(N:ℝ)*(2*π)*rayMetricCost N := by
    filter_upwards [hδsmall,eventually_gnomonic_dirichlet_integrable p hN hx hs] with ε hcut hI
    let mass (i : Fin N) (θ : ℝ) := ∫ r in (0:ℝ)..angularExit (S i) θ, physicalMassDensity ρ r (angularField (S i) θ r)
    let dir (i : Fin N) (θ : ℝ) := ∫ r in δ ε..angularExit (S i) θ, gnomonicRayDirichlet ρ (S i) θ r
    have hiM (i : Fin N) : IntegrableOn (mass i) (Ioo (-π) π) := gnomonic_mass_integrable p hN hx hs i
    have hiD (i : Fin N) : IntegrableOn (dir i) (Ioo (-π) π) := hI i
    have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioo (-π) π) := integrableOn_const measure_Ioo_lt_top.ne
    have hconstInt (c : ℝ) : (∫ _ : ℝ in Ioo (-π) π, c)=2*π*c := by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),intervalIntegral.integral_const]
      rw [smul_eq_mul]
      ring
    have hcomp (i : Fin N) : cellSectorAction (S i) ≤
        -(∫ t in Ioo (-π) π,mass i t)-(∫ t in Ioo (-π) π,dir i t)+log (δ ε)⁻¹+2*coreShift+
          (2*π)*(innerError coreShift (M i) (δ ε)+innerMassCost (δ ε)+rayMetricCost N) := by
      have hi₁ : IntegrableOn (fun t => -mass i t-dir i t) (Ioo (-π) π) := (hiM i).neg.sub (hiD i)
      have hi₂ : IntegrableOn (fun t => -mass i t-dir i t+log (δ ε)⁻¹/(2*π)) (Ioo (-π) π) := hi₁.add (hconst _)
      have hint : IntegrableOn (fun t => -mass i t-dir i t+log (δ ε)⁻¹/(2*π)+coreShift/π) (Ioo (-π) π) := hi₂.add (hconst _)
      have hf := cell_sector_action_lower hN hs i hcut
        (fun t => hM i t (δ ε) hcut.1 (hcut.2.trans (min_le_left ..)))
        (by simp only [meridian_action]; exact hint)
      dsimp only at hf
      simp_rw [meridian_action] at hf
      change cellSectorAction (S i) ≤ (∫ θ in Ioo (-π) π, -mass i θ-dir i θ+log (δ ε)⁻¹/(2*π)+coreShift/π)+_ at hf
      rw [integral_add hi₂ (hconst (coreShift/π)),integral_add hi₁ (hconst (log (δ ε)⁻¹/(2*π))),
        integral_sub (f := fun t => -mass i t) (hiM i).neg (hiD i),integral_neg,hconstInt,hconstInt] at hf
      convert hf using 1 <;> field_simp [pi_ne_zero] <;> ring
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcomp i)
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    change _ ≤ - (∑ i,∫ θ in Ioo (-π) π,mass i θ)-((∑ i,∫ θ in Ioo (-π) π,dir i θ)-_)-_+_+_+_+_
    dsimp only [U]
    simp only [Real.log_inv] at hh ⊢
    linarith only [hh]
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds hlim he
  simpa only [mul_zero,add_zero] using
    (show (∑ i,cellSectorAction (S i))-(N:ℝ)*log ρ-(N:ℝ)*(2*π)*rayMetricCost N ≤ orderedEnergy X-background*(N:ℝ)^2 by
      change 2*N*(coreShift-log ρ)-placedMassSum X-D≤_ at hl
      linarith only [h,hl])

/-- The unrounded lower error obtained by summing the genuine projected
cell areas, mass errors and Dirichlet errors on the sphere. -/
theorem orderedEnergy_calibrated_lower
    (hm : ∀ d m w, Admissible d m w → 0≤exactMargin d m w)
    {N : ℕ} (hN : 3≤N) {X : Configuration N} (hs : Separated X (2/sqrt N)) :
    baseline N-4817906.771 ≤ orderedEnergy X := by
  have hN₀ : 0<N := by omega
  have hsep : 0<2/sqrt (N:ℝ) := by positivity
  have hx : Function.Injective X := by
    intro i j he
    by_contra hn
    have hh := hs i j hn
    rw [he,dist_self] at hh
    linarith
  let p := X ⟨0,hN₀⟩
  have hc := configuration_sector_calibration p hN hx hs hm
  have he := configuration_geodesic_lower p hN₀ hx hs
  have hcost := all_ray_metric_cost hN₀
  have hbase := scaled_constant hN₀
  unfold baseline
  linarith only [hc,he,hcost,hbase]

/-- The manuscript's stated uniform bound follows for all separated
configurations from the single local sector certificate. -/
theorem theoremA_of_physical_sectors
    (hm : ∀ d m w, Admissible d m w → 0≤exactMargin d m w) : TheoremA := by
  intro N hN X hs
  linarith only [orderedEnergy_calibrated_lower hm hN hs]

end SphericalLogEnergy
