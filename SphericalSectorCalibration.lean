/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalSectorSummation
import SphericalFacetCount
import SectorReflection
import EquianharmonicPeriod
import PressureCalibration

noncomputable section
open Set Real Finset MeasureTheory
open scoped Classical
namespace SphericalLogEnergy
open Sector

def cellSectorAction (S : Finset ℂ) := circularAngle S*(diskAction-circularLoss)/(2*π) +
  ∑ a∈S, straightAction (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a)

private theorem facet_width_nonneg (S : Finset ℂ) (a : ℂ) : 0≤facetWidth (↑S) clipRadius a := by
  rcases Set.eq_empty_or_nonempty (facetParameters (↑S) clipRadius a) with he|hne
  · simp [facetWidth,facetLower,facetUpper,he]
  · refine div_nonneg (sub_nonneg.mpr ?_) (by norm_num)
    exact Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
      (csInf_le_csSup hne (facetParameters_compact ..).bddBelow (facetParameters_compact ..).bddAbove) (by norm_num))

private theorem cell_sector_calibration {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N)
    (hmargin : ∀ d m w, Admissible d m w → 0≤exactMargin d m w) :
    let S := siteSet X i (densityScale N)
    edgePressure*flatCellArea S+2*π*angleCoefficient+facetCoefficient*(physicalFacets X i).card≤cellSectorAction S := by
  let S := siteSet X i (densityScale N)
  let d (a : ℂ) := ‖a‖/2
  let m (a : ℂ) := facetMid (↑S) clipRadius a
  let w (a : ℂ) := facetWidth (↑S) clipRadius a
  have hco : (↑S : Set ℂ)=effectiveSites X i (densityScale N) := Set.Finite.coe_toFinset _
  have hn : ∀ a∈S, a≠0 := fun _ h => siteSet_nonzero hN hs i h
  have hsec (a : ℂ) (ha : a∈S) : edgePressure*flatArea (d a) (m a) (w a) + angleCoefficient*(2*w a) +
      (if 0<w a then facetCoefficient else 0) ≤ straightAction (d a) (m a) (w a) := by
    by_cases h : 0<w a
    · have had : Admissible (d a) |m a| (w a) := by
        have ha' := (effectiveSites_finite ..).mem_toFinset.mp ha
        unfold d m w
        rw [hco]
        apply physical_facet_admissible hN hs i ha'
        simpa only [←hco] using h
      have hm := hmargin _ _ _ had
      have hm' : 0≤exactMargin (d a) (m a) (w a) := by
        by_cases hpos : 0≤m a
        · simpa only [abs_of_nonneg hpos] using hm
        · simpa only [abs_of_neg (lt_of_not_ge hpos),exactMargin_reflect] using hm
      simp only [if_pos h]
      unfold exactMargin at hm'
      linarith only [hm']
    · have hzero : w a=0 := le_antisymm (not_lt.mp h) (facet_width_nonneg S a)
      simp [hzero,straightAction,flatArea]
  have hc := circular_action (circularAngle S)
  have hh := Finset.sum_le_sum hsec
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  have hcount : (∑ a∈S, if 0<w a then facetCoefficient else 0)=facetCoefficient*(physicalFacets X i).card := by
    rw [←Finset.sum_filter]
    have he : S.filter (fun a => 0<w a)=physicalFacets X i := by
      unfold w physicalFacets
      rw [hco]
    rw [he]
    simp [mul_comm]
  rw [hcount] at hh
  have ha := cell_angle_partition hn
  have hA := cell_flat_area_partition hn
  change edgePressure*flatCellArea S+2*π*angleCoefficient+_ ≤ cellSectorAction S
  rw [cellSectorAction,hc,hA,←ha]
  dsimp only [m,w,d] at hh
  rw [←Finset.mul_sum]
  linarith only [hh]

/-- Summing every genuine positive-width Voronoi facet gives the sharp
calibrated flat action, conditional only on the local sector certificate. -/
theorem configuration_sector_calibration {N : ℕ} (p : Point) (hN : 3≤N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (hmargin : ∀ d m w, Admissible d m w → 0≤exactMargin d m w) :
    N*latticeConstant-0.587 ≤ ∑ i, cellSectorAction (siteSet X i (densityScale N)) := by
  obtain ⟨hlo,hhi⟩ := physicalCalibrationEnclosures.alpha
  obtain ⟨_,hg⟩ := physicalCalibrationEnclosures.gamma
  norm_num [Archive.alphaBounds,Archive.sector_gammaBounds] at hlo hhi hg
  have hα : -0.05≤edgePressure := by linarith only [hlo]
  have hα' : edgePressure≤0 := by linarith only [hhi]
  have hγ : facetCoefficient≤0 := by linarith only [hg]
  have hJ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cell_sector_calibration (by omega : 0<N) hs i hmargin)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hJ
  have hf : (∑ i, ((physicalFacets X i).card:ℝ))≤6*N-12 := by
    have hin : 12≤6*N := by omega
    exact_mod_cast physical_facet_count hN hx hs
  apply flat_action_bound hα hα' hγ (physical_flat_area_bound p hN hx hs) hf
    (reference_calibration.trans Triangular.etaConstant_eq_latticeConstant)
  linarith only [hJ]

end SphericalLogEnergy
