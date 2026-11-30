/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalRayMetricBudget
import SphericalSectorFields
import SphericalCutoffControl

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace SphericalLogEnergy
open Sector

def directionalAction (S : Finset ℂ) (ρ δ : ℝ) (u : ℂ) :=
  let L := cellExit S clipRadius u
  let Z := directionField S u
  (-(∫ r in (0:ℝ)..L, physicalMassDensity ρ r (Z r))
    -(∫ r in δ..L, physicalDirichletDensity ρ r (deriv Z r) (directionDerivative S u r))
    +log δ⁻¹/(2*π)+coreShift/π)

def straightActionDensity (d m w θ : ℝ) :=
  let L := sectorLength d θ
  π*L^4/8-L^2/2+log L/(2*π)-edgeTrace L*(L^2-1/π)-sectorDirichlet d m w θ/(2*π)

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

theorem straight_directional_lower {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N)
    {a : ℂ} (ha : a∈siteSet X i (densityScale N)) (hne : (facetParameters (↑(siteSet X i (densityScale N))) clipRadius a).Nonempty)
    {θ : ℝ} (ht : θ∈Ioo (facetLower (↑(siteSet X i (densityScale N))) clipRadius a) (facetUpper (↑(siteSet X i (densityScale N))) clipRadius a))
    {δ M : ℝ} (hδ : δ∈Ioc 0 physicalInradius)
    (hM : ∀ φ, |angularField (siteSet X i (densityScale N)) φ δ-singularRadial δ-coreShift|≤M*δ) :
    let S := siteSet X i (densityScale N)
    straightActionDensity (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) θ
      -innerError coreShift M δ-innerMassCost δ-rayMetricCost N ≤ directionalAction S (densityScale N) δ (facetUnit a θ) := by
  let S := siteSet X i (densityScale N)
  let u := facetUnit a θ
  let d := ‖a‖/2
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let L := sectorLength d θ
  let V := fun r => trialRegular d m w r θ
  let A := fun r => deriv (trialRegular d m w r) θ
  have hn : ∀ b∈S,b≠0 := fun _ h => siteSet_nonzero hN hs i h
  have htc := show θ∈Icc _ _ from ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hu,he,heθ⟩ := facet_angular_interval hn clip_pos ha hne htc
  have hlen := angularExit_bounds hN hs i (a.arg+θ)
  change cellExit S clipRadius (meridianUnit (a.arg+θ)) ∈ Icc physicalInradius clipRadius at hlen
  rw [←facetUnit_angle (hn a ha),he] at hlen
  have hpos : 0<L := physicalInradius_pos.trans_le hlen.1
  have hV := physical_straight_radial_lipschitz hn ha hu
  dsimp only at hV
  rw [heθ] at hV
  obtain ⟨K,P,hP,hmatch⟩ := actual_regular_extension hn ha hne
  let B := fun r => deriv (fun t => extendedRegular P a r t) θ
  have hB : Measurable B := (extendedRegular_measurable_partials (hn a ha) hP).1.comp
    (show Measurable (fun r : ℝ => (r,θ)) from measurable_id.prodMk measurable_const)
  have hag : EqOn A B (Ioo 0 L) := by
    intro r hr
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with t ht'
    exact hmatch r ⟨hr.1.le,hr.2.le.trans hlen.2⟩ t ht'
  have hv0 : V 0=coreShift := by simpa [V,d,m,w,extendedRegular] using hmatch 0 ⟨le_rfl,clip_pos.le⟩ θ htc
  have hZ : directionField S u=fun r => singularRadial r+V r := funext fun r => straight_directionField hn ha hne htc r
  have hA (r : ℝ) : directionDerivative S u r=A r := by
    rw [straight_directionDerivative hn ha hne ht]
    change deriv (fun t => singularRadial r+trialRegular d m w r t) θ=deriv (trialRegular d m w r) θ
    simp only [deriv_const_add]
  have hup : |V δ-V 0|≤M*δ := by
    have h := hM (a.arg+θ)
    change |directionField S (meridianUnit (a.arg+θ)) δ-singularRadial δ-coreShift|≤_ at h
    rw [←facetUnit_angle (hn a ha),hZ] at h
    simpa only [add_sub_cancel_left,hv0] using h
  have hR (r : ℝ) (hr : r∈Ioo 0 L) :
      |directionField S u r|≤ -log r+36 ∧ |deriv (directionField S u) r|≤21/r+800*r ∧
      |directionDerivative S u r|≤3+6300*r^2 := straight_physical_bounds hN hs i ha hne ht hr.1 hr.2.le
  simp only [hZ,hA] at hR
  have hb := physical_ray_lower_at_cut hN (V := V) (A := A) hδ.1 (hδ.2.trans hlen.1) hlen.2
    (hV.mono (Icc_subset_Icc_right hlen.2)) hB hag K.coe_nonneg
    (fun r hr => by simpa only [B,abs_of_pos hr.1] using extendedRegular_angular_bound (hn a ha) hP r θ)
    hup (fun r hr => (hR r hr).1) (fun r hr => (hR r hr).2)
  have hborder : singularRadial L+V L=edgeTrace L := trial_on_facet (m := m) (w := w) hpos.ne'
  have hdir : (∫ r in (0:ℝ)..L, regularRayDensity V A r)=sectorDirichlet d m w θ := by
    simp only [sectorDirichlet,regularRayDensity,V,A,L,div_pow]
  rw [rayBoundary,hborder,hdir,hv0] at hb
  change straightActionDensity d m w θ-innerError coreShift M δ-innerMassCost δ-rayMetricCost N≤
    directionalAction S (densityScale N) δ u
  unfold directionalAction
  dsimp only
  rw [show cellExit S clipRadius u=L from he,hZ,funext hA]
  exact hb

theorem circular_directional_lower {S : Finset ℂ} (hn : ∀ a∈S,a≠0) {N : ℕ} (hN : 0<N) {θ δ M : ℝ}
    (hc : meridianUnit θ∈circleDirections S clipRadius) (hu : ∃! k, meridianUnit θ∈sectorDirections S clipRadius k)
    (hδ : δ∈Ioc 0 physicalInradius) (hM : |angularField S θ δ-singularRadial δ-coreShift|≤M*δ) :
    (diskAction-circularLoss)/(2*π)-innerError coreShift M δ-innerMassCost δ-rayMetricCost N ≤
      directionalAction S (densityScale N) δ (meridianUnit θ) := by
  let Z := fun r => singularRadial r+circleRegular r
  have hle : δ≤clipRadius := hδ.2.trans (min_le_left ..)
  have hv0 : circleRegular 0=coreShift := by simp [circleRegular]
  have hrad (r : ℝ) (hr : r∈Ioo 0 clipRadius) : deriv Z r=deriv vertexTrace r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact circleRegular_represents hs.1 hs.2.le
  have herr : |circleRegular δ-circleRegular 0|≤M*δ := by
    rw [angularField,clippedTrialRay_on_circle hn hc.1 hc.2 hδ.1 hle,←circleRegular_represents hδ.1 hle] at hM
    simpa [hv0] using hM
  have hb := physical_ray_lower_at_cut hN (V := circleRegular) (A := fun _ => 0) (B := fun _ => 0)
    hδ.1 hle le_rfl circleRegular_lipschitz measurable_const (fun _ _ => rfl) (K := 0) le_rfl (by simp)
    herr (fun r hr => (circleRegular_represents hr.1 hr.2.le).symm ▸ circular_trial_value_bound hr.1 hr.2.le)
    (fun r hr => ⟨(hrad r hr).symm ▸ circular_trial_radial_bound hr.1 hr.2,by simp; positivity⟩)
  have hborder := (circleRegular_represents clip_pos le_rfl).trans vertexTrace_clip
  have hscore : rayBoundary circleRegular clipRadius-circularLoss/(2*π)=(diskAction-circularLoss)/(2*π) := by
    rw [rayBoundary,hborder]; unfold diskAction; field_simp [Real.pi_ne_zero]; ring
  rw [circleRegular_energy,hscore,hv0] at hb
  unfold directionalAction
  dsimp only
  rw [hc.2]
  apply hb.trans (le_of_eq ?_)
  congr 3
  · apply congrArg Neg.neg
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne clipRadius] with r hn' hr
    have hh : r∈Ioc 0 clipRadius := by simpa [uIoc_of_le clip_pos.le] using hr
    rw [circleRegular_represents hh.1 hh.2,(circular_direction_derivatives hn hc hu ⟨hh.1,lt_of_le_of_ne hh.2 hn'⟩).1]
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne clipRadius] with r hn' hr
    have hh : r∈Ioc δ clipRadius := by simpa [uIoc_of_le hle] using hr
    have hri : r∈Ioo 0 clipRadius := ⟨hδ.1.trans hh.1,lt_of_le_of_ne hh.2 hn'⟩
    obtain ⟨_,hd,hA⟩ := circular_direction_derivatives hn hc hu hri
    rw [hd,hA,←hrad r hri]

end SphericalLogEnergy
