/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorAnnularLower
import SphericalMetricErrors
import MetricTransfer

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace SphericalLogEnergy
open Sector

def dirichletMajorant (r : ℝ) := (900+80660000*r^4)*r
def massMajorant (r : ℝ) := (-log r+36)*r^3
def innerMassCost (δ : ℝ) := ∫ r in (0:ℝ)..δ, 2*r*(-log r+36)
def rayMetricCost (N : ℕ) :=
  (∫ r in (0:ℝ)..clipRadius, dirichletMajorant r)/(N:ℝ) + 12*π/N*(∫ r in (0:ℝ)..clipRadius, massMajorant r)

private theorem dirichletMajorant_continuous : Continuous dirichletMajorant := by unfold dirichletMajorant; fun_prop
private theorem massMajorant_continuous : Continuous massMajorant := by
  have he : massMajorant=fun r => -(r^2*(r*log r))+36*r^3 := by funext r; unfold massMajorant; ring
  rw [he]
  exact ((continuous_id.pow 2).mul continuous_mul_log).neg.add (continuous_const.mul (continuous_id.pow 3))

private theorem innerMass_continuous : Continuous (fun r : ℝ => 2*r*(-log r+36)) := by
  have he : (fun r : ℝ => 2*r*(-log r+36))=fun r => -2*(r*log r)+72*r := by funext r; ring
  rw [he]
  exact (continuous_const.mul continuous_mul_log).add (continuous_const.mul continuous_id)

theorem innerMassCost_tendsTo_zero : Tendsto innerMassCost (𝓝[>] 0) (𝓝 0) := by
  have hc := intervalIntegral.continuous_primitive (fun a b => innerMass_continuous.intervalIntegrable (μ := volume) a b) 0
  unfold innerMassCost
  simpa only [intervalIntegral.integral_same] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity
private theorem clip_le_one : clipRadius≤1 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [radiusSq_bounds.2]⟩

def flatMass (V : ℝ → ℝ) (r : ℝ) := 2*r*(singularRadial r+V r)

private theorem flatMass_continuousOn {V : ℝ → ℝ} {L : ℝ} (hV : HasLipschitzBoundOn V (Icc 0 L)) :
    ContinuousOn (flatMass V) (Icc 0 L) := by
  obtain ⟨_,hv⟩ := hV
  have he : flatMass V = fun r => -2*(r*log r)+π*r^3+2*r*V r := by funext r; unfold flatMass singularRadial; ring
  rw [he]
  exact (((continuous_const.mul continuous_mul_log).add (continuous_const.mul (continuous_id.pow 3))).continuousOn).add
    ((continuous_const.mul continuous_id).continuousOn.mul hv.continuousOn)

private theorem massMajorant_nonnegative {r : ℝ} (hr : r∈Ioc 0 clipRadius) : 0≤massMajorant r := by
  apply mul_nonneg _ (pow_nonneg hr.1.le 3)
  linarith [log_nonpos hr.1.le (hr.2.trans clip_le_one)]

theorem all_ray_metric_cost {N : ℕ} (hN : 0<N) : N*(2*π)*rayMetricCost N <4817583.975+322.209 := by
  have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [rayMetricCost]
  calc
    _ = 2*π*(∫ r in (0:ℝ)..clipRadius, dirichletMajorant r)+12*π*(2*π*(∫ r in (0:ℝ)..clipRadius, massMajorant r)) := by field_simp <;> ring
    _ < _ := add_lt_add integrated_dirichlet_majorant integrated_mass_majorant

/-- Transfer one complete cut ray from its planar action to its exact spherical
mass and Dirichlet terms. The two projective metric errors are integrated
once and the mass omitted below the common cutoff tends to zero. -/
theorem physical_ray_lower_at_cut {N : ℕ} (hN : 0<N) {V A B : ℝ → ℝ} {δ L K M : ℝ}
    (hδ : 0<δ) (hle : δ≤L) (hR : L≤clipRadius) (hV : HasLipschitzBoundOn V (Icc 0 L))
    (hm : Measurable B) (he : EqOn A B (Ioo 0 L))
    (hK : 0≤K) (hbound : ∀ r ∈ Ioo 0 L, ‖B r‖≤r*K)
    (hδV : |V δ-V 0|≤M*δ)
    (hz : ∀ r∈Ioo 0 L, |singularRadial r+V r|≤ -log r+36)
    (hgrad : ∀ r∈Ioo 0 L, |deriv (fun t => singularRadial t+V t) r|≤21/r+800*r ∧ |A r|≤3+6300*r^2) :
    rayBoundary V L-(∫ r in (0:ℝ)..L, regularRayDensity V A r)/(2*π)
      -innerError (V 0) M δ-innerMassCost δ-rayMetricCost N ≤
      -(∫ r in (0:ℝ)..L, physicalMassDensity (densityScale N) r (singularRadial r+V r))
      -(∫ r in δ..L, physicalDirichletDensity (densityScale N) r (deriv (fun t => singularRadial t+V t) r) (A r))
      +log δ⁻¹/(2*π)+V 0/π := by
  let Z := fun (t : ℝ) => singularRadial t+V t
  let D := fun r => flatDirichletDensity r (deriv Z r) (A r)
  let P := fun r => physicalDirichletDensity (densityScale N) r (deriv Z r) (A r)
  let H := fun r => physicalMassDensity (densityScale N) r (Z r)
  let F := flatMass V
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hL := hδ.le.trans hle
  have hsub : Icc δ L ⊆ Icc 0 L := Icc_subset_Icc_left hδ.le
  have hsub' : Ioo δ L ⊆ Ioo 0 L := Ioo_subset_Ioo_left hδ.le
  have hρ : 0<densityScale N := by unfold densityScale; positivity
  have hf := flatMass_continuousOn hV
  have hFi : IntervalIntegrable F volume 0 L := by apply ContinuousOn.intervalIntegrable; simpa only [uIcc_of_le hL,F] using hf
  have hFP : IntervalIntegrable F volume δ L := by apply ContinuousOn.intervalIntegrable; simpa only [uIcc_of_le hle,F] using hf.mono hsub
  have hF0 : IntervalIntegrable F volume 0 δ := by apply ContinuousOn.intervalIntegrable; simpa only [uIcc_of_le hδ.le,F] using hf.mono (Icc_subset_Icc_right hle)
  have hg (r : ℝ) : 0<gnomonicFactor (densityScale N) r := by unfold gnomonicFactor; positivity
  have hHi : IntervalIntegrable H volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    apply hf.div (by unfold gnomonicFactor; fun_prop) (fun r _ => (pow_pos (hg r) 3).ne')
  have hDmajor : (∫ r in δ..L, dirichletMajorant r)≤∫ r in (0:ℝ)..clipRadius, dirichletMajorant r := by
    apply intervalIntegral.integral_mono_interval hδ.le hle hR _ (dirichletMajorant_continuous.intervalIntegrable ..)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    unfold dirichletMajorant
    exact mul_nonneg (by positivity) hr.1.le
  have hMmajor : (∫ r in (0:ℝ)..L, massMajorant r)≤∫ r in (0:ℝ)..clipRadius, massMajorant r := by
    apply intervalIntegral.integral_mono_interval le_rfl hL hR _ (massMajorant_continuous.intervalIntegrable ..)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact massMajorant_nonnegative hr
  have hH : (∫ r in (0:ℝ)..L, H r) ≤(∫ r in (0:ℝ)..L, F r)+12*π/N*(∫ r in (0:ℝ)..clipRadius, massMajorant r) := by
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hMmajor (by positivity : 0≤12*π/N)) _)
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hFi ((massMajorant_continuous.intervalIntegrable ..).const_mul _)]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hL hHi (hFi.add ((massMajorant_continuous.intervalIntegrable ..).const_mul _))
    intro r hr
    have h := le_of_abs_le (physical_mass_error hN hr.1 (hz r hr))
    change H r≤F r+12*π/N*massMajorant r
    change H r-F r≤12*π/N*massMajorant r at h
    linarith
  have hM₀ : (∫ r in (0:ℝ)..δ, F r) ≤ innerMassCost δ := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hF0 (innerMass_continuous.intervalIntegrable ..)
    intro r hr
    exact mul_le_mul_of_nonneg_left (le_of_abs_le (hz r ⟨hr.1,hr.2.trans_le hle⟩)) (by linarith [hr.1] : 0≤2*r)
  have hflat := flat_ray_integrable hδ hle (hV.mono hsub) hm (he.mono hsub') hK (fun r h => hbound r (hsub' h))
  have heD (r : ℝ) (hr : r≠0) : D r = -F r-flatRayDensity V A r := by
    unfold D F flatMass flatRayDensity flatDirichletDensity Z
    field_simp [hr,Real.pi_ne_zero]; ring
  have hD : IntervalIntegrable D volume δ L := by
    apply (hFP.neg.sub hflat).congr
    intro r hr
    have hh : r∈Ioc δ L := by simpa only [uIoc_of_le hle] using hr
    exact (heD r (hδ.trans hh.1).ne').symm
  have hP : (∫ r in δ..L, P r) ≤ (∫ r in δ..L, D r)+(∫ r in (0:ℝ)..clipRadius, dirichletMajorant r)/N := by
    apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_right hDmajor hn.le) _)
    rw [←intervalIntegral.integral_div,←intervalIntegral.integral_add hD ((dirichletMajorant_continuous.intervalIntegrable ..).div_const _)]
    rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      unfold P physicalDirichletDensity
      exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hδ.trans hr.1).le (hg r).le) (sq_nonneg _))
        (div_nonneg (sq_nonneg _) (mul_nonneg (hδ.trans hr.1).le (hg r).le))) (by positivity)
    · exact (hD.add ((dirichletMajorant_continuous.intervalIntegrable ..).div_const _)).1
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne L)] with r hr hrL
      have hri : r∈Ioo 0 L := ⟨hδ.trans hr.1,lt_of_le_of_ne hr.2 hrL⟩
      obtain ⟨hvr,hvt⟩ := hgrad r hri
      have h := le_of_abs_le (physical_dirichlet_error hN hri.1 hvr hvt)
      change P r-D r≤dirichletMajorant r/N at h
      change P r≤D r+dirichletMajorant r/N
      linarith
  have hsplit : (∫ r in δ..L, flatRayDensity V A r) = -(∫ r in δ..L, F r)-(∫ r in δ..L, D r) := by
    rw [←intervalIntegral.integral_neg]
    change _ = (∫ r in δ..L, (-F) r)-(∫ r in δ..L, D r)
    rw [←intervalIntegral.integral_sub hFP.neg hD]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hle] at hr
    have ht := heD r (hδ.trans_le hr.1).ne'
    change flatRayDensity V A r = -F r-D r
    linarith only [ht]
  have hcomparison := flat_ray_lower_at_cut hδ hle hV hm he hK hbound hδV
  rw [hsplit] at hcomparison
  have hs := intervalIntegral.integral_add_adjacent_intervals hF0 hFP
  change _ ≤ -(∫ r in (0:ℝ)..L, H r)-(∫ r in δ..L, P r)+log δ⁻¹/(2*π)+V 0/π
  unfold rayMetricCost
  linarith only [hcomparison,hH,hP,hM₀,hs]

end SphericalLogEnergy
