/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorRegularExtension
import SectorActionLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology NNReal
namespace SphericalLogEnergy.Sector

private theorem measurable_regular_ray {V A : ℝ → ℝ} (h : Measurable A) : Measurable (regularRayDensity V A) :=
  (((measurable_deriv V).pow_const 2).add ((h.div measurable_id).pow_const 2)).mul measurable_id

/-- A Lipschitz radial correction whose angular derivative vanishes linearly
has integrable polar Dirichlet density, including across the logarithmic pole. -/
theorem regular_ray_integrable {V A B : ℝ → ℝ} {l L K : ℝ} (hl : 0≤l) (hL : l≤L)
    (hV : HasLipschitzBoundOn V (Icc l L)) (hB : Measurable B)
    (hAB : EqOn A B (Ioo l L)) (hK : 0≤K) (hb : ∀ r ∈ Ioo l L, ‖B r‖≤r*K) :
    IntegrableOn (regularRayDensity V A) (Icc l L) := by
  obtain ⟨M,hM⟩ := hV
  apply (integrableOn_Icc_iff_integrableOn_Ioo (μ := volume)).mpr
  have hm := (measurable_regular_ray (V := V) hB).aestronglyMeasurable (μ := volume.restrict (Ioo l L))
  have hc : IntegrableOn (fun _ : ℝ => ((M:ℝ)^2+K^2)*L) (Ioo l L) := integrableOn_const measure_Ioo_lt_top.ne
  have hi : IntegrableOn (regularRayDensity V B) (Ioo l L) := by
    apply hc.mono' hm
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    have hrp : 0<r := hl.trans_lt hr.1
    have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) hM
    have hratio : |B r/r| ≤ K := by
      rw [abs_div,abs_of_pos hrp,div_le_iff₀ hrp,mul_comm]
      exact hb r hr
    have h₁ := (sq_le_sq₀ (abs_nonneg (deriv V r)) M.coe_nonneg).mpr hd
    have h₂ := (sq_le_sq₀ (abs_nonneg (B r/r)) hK).mpr hratio
    simp only [sq_abs] at h₁ h₂
    rw [regularRayDensity,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (add_le_add h₁ h₂) hr.2.le hrp.le (by positivity)
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  rw [regularRayDensity,regularRayDensity,hAB hr]

/-- The manuscript's actual angular derivative has a measurable representative
on each interior ray; its bound and the radial Lipschitz theorem make its exact
regular energy integrable on the entire radial interval. -/
theorem physical_regular_ray_integrable {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {a : ℂ} (ha : a ∈ S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty)
    {θ : ℝ} (hθ : θ ∈ Ioo (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a)) :
    let V := fun r => trialRegular (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) r θ
    let A := fun r => deriv (trialRegular (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) r) θ
    IntegrableOn (regularRayDensity V A) (Icc 0 clipRadius) := by
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let d := ‖a‖/2
  let V := fun r => trialRegular d m w r θ
  let A := fun r => deriv (trialRegular d m w r) θ
  obtain ⟨K,P,hP,hmatch⟩ := actual_regular_extension hn ha hne
  let B := fun r => deriv (fun t => extendedRegular P a r t) θ
  have hR : 0<clipRadius := by unfold clipRadius radiusSq; positivity
  obtain ⟨hu,_,heθ⟩ := facet_angular_interval hn hR ha hne ⟨hθ.1.le,hθ.2.le⟩
  have hV := physical_straight_radial_lipschitz hn ha hu
  dsimp only at hV
  rw [heθ] at hV
  have hB : Measurable B := (extendedRegular_measurable_partials (hn a ha) hP).1.comp
    (show Measurable (fun r : ℝ => (r,θ)) from measurable_id.prodMk measurable_const)
  apply regular_ray_integrable (B := B) le_rfl hR.le hV hB _ K.coe_nonneg
  · intro r hr
    simpa [B,abs_of_pos hr.1] using extendedRegular_angular_bound (hn a ha) hP r θ
  · intro r hr
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact hmatch r ⟨hr.1.le,hr.2.le⟩ t ⟨ht.1.le,ht.2.le⟩

theorem regular_ray_primitive_limit {V A : ℝ → ℝ} {L : ℝ} (hL : 0<L)
    (h : IntegrableOn (regularRayDensity V A) (Icc 0 L)) :
    Tendsto (fun ε => ∫ r in ε..L, regularRayDensity V A r) (𝓝[>] 0)
      (𝓝 (∫ r in (0:ℝ)..L, regularRayDensity V A r)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval_left (show IntegrableOn (regularRayDensity V A) (uIcc 0 L) by simpa [uIcc_of_le hL.le] using h)
  have hat := hc 0 left_mem_uIcc
  apply hat.tendsto.mono_left
  rw [uIcc_of_le hL.le]
  apply nhdsWithin_le_of_mem
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hL)] with r hr hr'
  exact ⟨(show 0<r from hr).le,(show r<L from hr').le⟩

end SphericalLogEnergy.Sector
