/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorRayIntegrability

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace SphericalLogEnergy.Sector

theorem flat_ray_integrable {V A B : ℝ → ℝ} {δ L K : ℝ} (hδ : 0<δ) (hle : δ≤L)
    (hV : HasLipschitzBoundOn V (Icc δ L)) (hm : Measurable B)
    (he : EqOn A B (Ioo δ L)) (hK : 0≤K) (hbound : ∀ r ∈ Ioo δ L, ‖B r‖ ≤ r*K) :
    IntervalIntegrable (flatRayDensity V A) volume δ L := by
  let Z := fun r => singularRadial r+V r
  have hq : HasLipschitzBoundOn singularRadial (Icc δ L) := .smooth isCompact_Icc (by
    intro r hr
    unfold singularRadial
    fun_prop (disch := exact (hδ.trans_le hr.1).ne'))
  have hZ : HasLipschitzBoundOn Z (Icc δ L) := hq.add hV
  have hreg := regular_ray_integrable hδ.le hle hZ hm he hK hbound
  obtain ⟨C,hC⟩ := hZ
  have hv : ContinuousOn (fun r => -2*Z r*r) (Icc δ L) := (continuousOn_const.mul hC.continuousOn).mul continuousOn_id
  have hi := ((hv.integrableOn_compact isCompact_Icc).sub (hreg.div_const (2*π)))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hi

/-- After subtracting the actual regular radial Dirichlet integral the flat
finite part is the boundary term minus the full regular energy. -/
theorem flat_ray_action_limit {V A B : ℝ → ℝ} {L K : ℝ} (hL : 0<L) (hV : HasLipschitzBoundOn V (Icc 0 L))
    (hm : Measurable B) (he : EqOn A B (Ioo 0 L)) (hK : 0≤K) (hbound : ∀ r ∈ Ioo 0 L, ‖B r‖ ≤ r*K) :
    Tendsto (fun δ => (∫ r in δ..L, flatRayDensity V A r)+log δ⁻¹/(2*π)+V 0/π) (𝓝[>] 0)
      (𝓝 (rayBoundary V L-(∫ r in (0:ℝ)..L, regularRayDensity V A r)/(2*π))) := by
  have hi := regular_ray_integrable le_rfl hL.le hV hm he hK hbound
  have hr := regular_ray_primitive_limit hL hi
  have hh := (ray_action_limit (A := A) hL hV).sub (hr.div_const (2*π))
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL)] with δ hδ hl
  have hp : 0<δ := hδ
  have hle : δ≤L := (show δ<L from hl).le
  have hsub : Icc δ L ⊆ Icc 0 L := fun _ h => ⟨hp.le.trans h.1,h.2⟩
  have hsub' : Ioo δ L ⊆ Ioo 0 L := fun _ h => ⟨hp.trans h.1,h.2⟩
  have hflat := flat_ray_integrable hp hle (hV.mono hsub) hm (he.mono hsub') hK (fun r h => hbound r (hsub' h))
  have hreg := (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (hi.mono hsub le_rfl)
  rw [intervalIntegral.integral_add hflat (hreg.div_const _),intervalIntegral.integral_div]
  ring

/-- The genuine straight-sector finite part on an interior physical ray. The
only surviving terms are its edge trace and the manuscript's sectorDirichlet. -/
theorem physical_straight_action_limit {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {a : ℂ} (ha : a ∈ S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty)
    {θ : ℝ} (hθ : θ ∈ Ioo (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a)) :
    let d := ‖a‖/2
    let L := sectorLength d θ
    let m := facetMid (↑S) clipRadius a
    let w := facetWidth (↑S) clipRadius a
    let V := fun r => trialRegular d m w r θ
    let A := fun r => deriv (trialRegular d m w r) θ
    Tendsto (fun δ => (∫ r in δ..L, flatRayDensity V A r)+log δ⁻¹/(2*π)+coreShift/π) (𝓝[>] 0)
      (𝓝 (π*L^4/8-L^2/2+log L/(2*π)-edgeTrace L*(L^2-1/π)-sectorDirichlet d m w θ/(2*π))) := by
  let d := ‖a‖/2
  let L := sectorLength d θ
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let V := fun r => trialRegular d m w r θ
  let A := fun r => deriv (trialRegular d m w r) θ
  have hR : 0<clipRadius := by unfold clipRadius radiusSq; positivity
  obtain ⟨hu,hLen,heθ⟩ := facet_angular_interval hn hR ha hne ⟨hθ.1.le,hθ.2.le⟩
  have hL : 0<L := (cellExit_pos S hR _).trans_eq hLen
  have hmL : L≤clipRadius := by
    have hb := (clippedPlanarCell_mem.mp (cellExit_mem S hn hR hu.1)).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (cellExit_pos S hR _),hu.1,mul_one,hLen] at hb
    exact hb
  have hV := physical_straight_radial_lipschitz hn ha hu
  dsimp only at hV
  rw [heθ] at hV
  obtain ⟨K,P,hP,hmatch⟩ := actual_regular_extension hn ha hne
  let B := fun r => deriv (fun t => extendedRegular P a r t) θ
  have hB : Measurable B := (extendedRegular_measurable_partials (hn a ha) hP).1.comp
    (show Measurable (fun r : ℝ => (r,θ)) from measurable_id.prodMk measurable_const)
  have he : EqOn A B (Ioo 0 L) := by
    intro r hr
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact hmatch r ⟨hr.1.le,hr.2.le.trans hmL⟩ t ⟨ht.1.le,ht.2.le⟩
  have hv0 : V 0=coreShift := by simpa [V,d,m,w,extendedRegular] using hmatch 0 ⟨le_rfl,hR.le⟩ θ ⟨hθ.1.le,hθ.2.le⟩
  have hborder : singularRadial L + V L = edgeTrace L := trial_on_facet (m := m) (w := w) hL.ne'
  have hdir : (∫ r in (0:ℝ)..L, regularRayDensity V A r) = sectorDirichlet d m w θ := by
    unfold sectorDirichlet
    simp only [regularRayDensity,div_pow,V,A,L]
  have h := flat_ray_action_limit (V := V) (A := A) hL (hV.mono (Icc_subset_Icc_right hmL)) hB he K.coe_nonneg (fun r hr =>
    by simpa only [B,abs_of_pos hr.1] using extendedRegular_angular_bound (hn a ha) hP r θ)
  rw [hv0,rayBoundary,hborder,hdir] at h
  exact h

end SphericalLogEnergy.Sector
