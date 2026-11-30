/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPhysicalRays
import SectorPhysicalAction

noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology
namespace SphericalLogEnergy
open Sector

def physicalInradius := min clipRadius (1/sqrt π/2)

theorem physicalInradius_pos : 0<physicalInradius := lt_min (by unfold clipRadius radiusSq; positivity) (by positivity)

theorem physical_cell_inner_ball {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) :
    closedBall (0:ℂ) physicalInradius ⊆ clippedPlanarCell (↑(siteSet X i (densityScale N))) clipRadius := by
  have hsep (a : ℂ) (ha : a∈siteSet X i (densityScale N)) : 2*physicalInradius≤‖a‖ := by
    have h := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
    unfold physicalInradius; linarith [min_le_right clipRadius (1/sqrt π/2)]
  have hh := clippedPlanarCell_inner_ball (S := (↑(siteSet X i (densityScale N)))) (σ := 2*physicalInradius)
    (R := clipRadius) (by linarith [show physicalInradius≤clipRadius from min_le_left ..]) hsep
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hh

theorem angularExit_bounds {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) (θ : ℝ) :
    angularExit (siteSet X i (densityScale N)) θ ∈ Icc physicalInradius clipRadius := by
  let S := siteSet X i (densityScale N)
  let u := meridianUnit θ
  have hn : ∀ a∈S, a≠0 := fun _ ha => siteSet_nonzero hN hs i ha
  have hR : 0<clipRadius := physicalInradius_pos.trans_le (min_le_left ..)
  have hu := norm_meridianUnit θ
  have hin := physical_cell_inner_ball hN hs i
  have he := (clipped_cell_on_ray S hn hR hu physicalInradius_pos.le).mp (hin (by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos physicalInradius_pos,hu,mul_one]))
  have hb := (clippedPlanarCell_mem.mp (cellExit_mem S hn hR hu)).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (cellExit_pos S hR _),hu,mul_one] at hb
  exact ⟨he,hb⟩

theorem angularField_uniform_apex {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) :
    ∃ K : ℝ, 0≤K ∧ ∀ θ r : ℝ, 0<r → r≤clipRadius →
      |angularField (siteSet X i (densityScale N)) θ r-singularRadial r-coreShift|≤K*r := by
  let S := siteSet X i (densityScale N)
  have hR : 0<clipRadius := physicalInradius_pos.trans_le (min_le_left ..)
  have hn : ∀ a∈S, a≠0 := fun _ ha => siteSet_nonzero hN hs i ha
  let d := physicalInradius
  have hd : 0<d := physicalInradius_pos
  obtain ⟨M,hm,hb⟩ := clippedTrialRay_apex S hn hd (min_le_left ..) (physical_cell_inner_ball hN hs i)
  refine ⟨19/clipRadius+clipRadius/d^2*(M+19),by positivity,?_⟩
  intro θ r hr hle
  apply (hb (norm_meridianUnit θ) hr hle).trans
  have hcmp : r^2≤r*clipRadius := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hle)]
  have hcmp' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcmp (sq_nonneg d)) (by linarith : 0≤M+19)
  rw [div_pow]
  linarith only [hcmp',show r/clipRadius*19=19/clipRadius*r by ring,show r*clipRadius/d^2*(M+19)=clipRadius/d^2*(M+19)*r by ring]

theorem eventually_all_radial_cuts {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε∈Ico 0 π ∧ 0<tan (ε/2) ∧
      ∀ i θ, tan (ε/2)<chartExit (densityScale N) (siteSet X i (densityScale N)) θ := by
  let ρ := densityScale N
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have ht : Tendsto (fun ε : ℝ => tan (ε/2)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun u : ℝ => u/2) (𝓝[>] 0) (𝓝 0) := by simpa using ((continuousAt_id (x := (0:ℝ))).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def,tan_zero] using (continuousAt_tan.mpr (by simp : cos (0:ℝ)≠0)).tendsto.comp hh
  have hρt : Tendsto (fun ε : ℝ => ρ*tan ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuousAt_tan.mpr (by simp : cos (0:ℝ)≠0)).const_mul ρ).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pi_pos),
    ht.eventually (Iio_mem_nhds zero_lt_one),hρt.eventually (Iio_mem_nhds physicalInradius_pos)] with ε hp hπ hsmall hcut
  have hε : 0<ε := hp
  have hε' : ε<π := hπ
  have htan : 0<tan (ε/2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  refine ⟨⟨hε.le,hε'⟩,htan,?_⟩
  intro i θ
  obtain ⟨hU,he⟩ := chartExit_spec hρ (siteSet X i ρ) θ
  apply ((gnomonicRadius_strictMono hρ).lt_iff_lt ⟨htan.le,hsmall⟩ ⟨hU.1.le,hU.2⟩).mp
  rw [gnomonic_cutoff,he]
  exact (show ρ*tan ε<physicalInradius from hcut).trans_le (angularExit_bounds hN hs i θ).1

end SphericalLogEnergy
