/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorPhysicalAction
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Real MeasureTheory Metric Filter
open scoped Topology NNReal
namespace SphericalLogEnergy.Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

private theorem extended_radial_bound {K : ℝ≥0} {P : ℝ × ℂ → ℝ} (hp : LipschitzWith K P) (a : ℂ) (l u : ℝ) :
    ∃ M : ℝ≥0, ∀ θ ∈ Icc l u, LipschitzOnWith M (fun r => extendedRegular P a r θ) (Icc 0 clipRadius) := by
  let D := Icc (0:ℝ) clipRadius ×ˢ Icc l u
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  let H (v : ℝ × ℝ) := (v.1,facetUnit a v.2)
  have hc : ContDiff ℝ 1 (facetUnit a) := by
    change ContDiff ℝ 1 (fun θ : ℝ => (‖a‖⁻¹ • a)*(Complex.ofRealCLM (cos θ)+Complex.ofRealCLM (sin θ)*Complex.I))
    fun_prop
  have hH : HasLipschitzBoundOn H D := .smooth hD (fun v _ => contDiffAt_fst.prodMk (hc.contDiffAt.comp v contDiffAt_snd))
  obtain ⟨J,hJ⟩ := hH
  have hP : HasLipschitzBoundOn (fun v => P (H v)) D := ⟨_,hp.comp_lipschitzOnWith hJ⟩
  have hid : HasLipschitzBoundOn (fun v : ℝ × ℝ => v.1) D := ⟨1,LipschitzWith.prod_fst.lipschitzOnWith⟩
  have hQ : HasLipschitzBoundOn (fun v : ℝ × ℝ => π*v.1^2/2) D := .smooth hD (fun v _ => by fun_prop)
  obtain ⟨M,hM⟩ := ((HasLipschitzBoundOn.const coreShift).add (hid.mul hD hP)).sub hQ
  refine ⟨M,fun θ hθ => LipschitzOnWith.of_dist_le_mul (fun r hr s hs => ?_)⟩
  simpa only [extendedRegular,H,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg (x := r) (y := s))] using hM.dist_le_mul (r,θ) ⟨hr,hθ⟩ (s,θ) ⟨hs,hθ⟩

/-- Angular integrability of the actual sector Dirichlet integral. Its apparent
polar singularity is controlled by an angular derivative of order r. -/
theorem sectorDirichlet_integrableOn {S : Finset ℂ} (hn : ∀ a∈S, a≠0) {a : ℂ} (ha : a∈S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty) :
    let m := facetMid (↑S) clipRadius a
    let w := facetWidth (↑S) clipRadius a
    IntegrableOn (sectorDirichlet (‖a‖/2) m w) (Ioo (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a)) := by
  let l := facetLower (↑S) clipRadius a
  let u := facetUpper (↑S) clipRadius a
  let d := ‖a‖/2
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  let L := sectorLength d
  obtain ⟨K,P,hP,hmatch⟩ := actual_regular_extension hn ha hne
  let E := extendedRegular P a
  let B (z : ℝ × ℝ) := regularRayDensity (fun r => E r z.2) (fun r => deriv (E r) z.2) z.1
  obtain ⟨hθmeas,hrmeas⟩ := extendedRegular_measurable_partials (hn a ha) hP
  have hB : Measurable B := ((hrmeas.pow_const 2).add ((hθmeas.div measurable_fst).pow_const 2)).mul measurable_fst
  let T := {z : ℝ × ℝ | 0<z.1 ∧ z.1≤L z.2}
  have hT : MeasurableSet T := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst (measurable_const.div (Real.continuous_cos.measurable.comp measurable_snd)))
  let J (θ : ℝ) := ∫ r : ℝ, T.indicator B (r,θ)
  have hJ : StronglyMeasurable J := (hB.indicator hT).stronglyMeasurable.integral_prod_left'
  have hL (θ : ℝ) (hθ : θ∈Icc l u) : L θ∈Ioc 0 clipRadius := by
    obtain ⟨hu,he,_⟩ := facet_angular_interval hn clip_pos ha hne hθ
    have hb := (clippedPlanarCell_mem.mp (cellExit_mem S hn clip_pos hu.1)).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (cellExit_pos S clip_pos _),hu.1,mul_one,he] at hb
    exact ⟨(cellExit_pos S clip_pos _).trans_eq he,hb⟩
  have hJeq (θ : ℝ) (hθ : θ∈Icc l u) : J θ=∫ r in (0:ℝ)..L θ, B (r,θ) := by
    rw [intervalIntegral.integral_of_le (hL θ hθ).1.le,←integral_indicator measurableSet_Ioc]
    rfl
  obtain ⟨M,hM⟩ := extended_radial_bound hP a l u
  let C := ((M:ℝ)^2+K^2)*clipRadius
  have hbound (θ : ℝ) (hθ : θ ∈ Ioo l u) : ‖J θ‖ ≤ C*clipRadius := by
    let hθc : θ∈Icc l u := ⟨hθ.1.le,hθ.2.le⟩
    have hlen := hL θ hθc
    rw [hJeq θ hθc]
    have h : ‖∫ r in (0:ℝ)..L θ, B (r,θ)‖ ≤ C*|L θ-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
      filter_upwards [volume.ae_ne clipRadius] with r hn' hr
      have hr' : r ∈ Ioc 0 (L θ) := by simpa [uIoc_of_le hlen.1.le] using hr
      have hrr : r<clipRadius := lt_of_le_of_ne (hr'.2.trans hlen.2) hn'
      have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr'.1 hrr) (hM θ hθc)
      have hder := extendedRegular_angular_bound (hn a ha) hP r θ
      have hratio : |deriv (E r) θ/r|≤K := by
        rw [abs_div,abs_of_pos hr'.1,div_le_iff₀ hr'.1,mul_comm]
        simpa only [E,Real.norm_eq_abs,abs_of_pos hr'.1] using hder
      have h₁ := (sq_le_sq₀ (abs_nonneg _) M.coe_nonneg).mpr hd
      have h₂ := (sq_le_sq₀ (abs_nonneg _) K.coe_nonneg).mpr hratio
      simp only [sq_abs,Real.norm_eq_abs] at h₁ h₂
      change ‖((deriv (fun t => E t θ) r)^2+(deriv (E r) θ/r)^2)*r‖≤C
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr'.1.le)]
      exact mul_le_mul (add_le_add h₁ h₂) hrr.le hr'.1.le (by positivity)
    simpa only [sub_zero,abs_of_pos hlen.1] using h.trans
      (mul_le_mul_of_nonneg_left (show |L θ-0|≤clipRadius by simpa [abs_of_pos hlen.1] using hlen.2) (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) clip_pos.le))
  have hInt : IntegrableOn J (Ioo l u) := by
    apply (integrableOn_const (C := C*clipRadius) measure_Ioo_lt_top.ne).mono' hJ.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ
    exact hbound θ hθ
  apply hInt.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with θ hθ
  have hθc : θ∈Icc l u := ⟨hθ.1.le,hθ.2.le⟩
  have hlen := hL θ hθc
  rw [hJeq θ hθc]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne clipRadius] with r hn' hr
  have hr' : r ∈ Ioc 0 (L θ) := by simpa [uIoc_of_le hlen.1.le] using hr
  have hrr : r<clipRadius := lt_of_le_of_ne (hr'.2.trans hlen.2) hn'
  have hrad : (fun s => trialRegular d m w s θ) =ᶠ[𝓝 r] (fun s => E s θ) := by
    filter_upwards [Icc_mem_nhds hr'.1 hrr] with s hs
    exact hmatch s hs θ hθc
  have hang : trialRegular d m w r =ᶠ[𝓝 θ] E r := by
    filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with t ht
    exact hmatch r ⟨hr'.1.le,hrr.le⟩ t ht
  change ((deriv (fun s => E s θ) r)^2+(deriv (E r) θ/r)^2)*r=_
  change _=((deriv (fun s => trialRegular d m w s θ) r)^2+(deriv (trialRegular d m w r) θ)^2/r^2)*r
  rw [hrad.deriv_eq,hang.deriv_eq,div_pow]

end SphericalLogEnergy.Sector
