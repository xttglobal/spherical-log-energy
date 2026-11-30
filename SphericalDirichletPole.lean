/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalAtlasGreen
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

/-- Tangential gradient of a physical logarithmic site potential on the unit sphere. -/
def poleGradient (x y : Point) : Space :=
  (dist y x ^ 2)⁻¹ • ((x : Space) - ⟪(y:Space),(x:Space)⟫_ℝ • (y:Space))

theorem spherical_chord_sq (x y : Point) :
    dist y x^2 = 2-2*⟪(y:Space),(x:Space)⟫_ℝ := by
  change dist (y:Space) (x:Space)^2 = _
  rw [dist_eq_norm,norm_sub_sq_real,norm_eq_of_mem_sphere y,norm_eq_of_mem_sphere x]
  ring

theorem poleGradient_norm_sq {x y : Point} (h : y ≠ x) :
    ‖poleGradient x y‖^2 = (dist y x^2)⁻¹ - 1/4 := by
  have hu := norm_eq_of_mem_sphere y
  have hv := norm_eq_of_mem_sphere x
  have hd := spherical_chord_sq x y
  rw [real_inner_comm (x:Space) (y:Space)] at hd
  have hn : dist y x ≠ 0 := dist_ne_zero.mpr h
  rw [poleGradient,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_sq_real,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm (x:Space) (y:Space),hu,hv]
  field_simp [hn]
  rw [hd]
  ring

theorem radial_kernel_area (p x : Point) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ y, f (dist y x) ∂sphereArea p) =
      ∫ z : ℂ, chartAreaDensity z * f (2/chartScale z) := by
  rw [integral_sphereArea p (f := fun y => f (dist y x)) (hf.comp (continuous_id.dist continuous_const).measurable)]
  by_cases hx : x=p
  · subst x; simp_rw [chartPoint_dist_pole]
  obtain ⟨w,rfl⟩ := exists_chartPoint p x hx
  rw [switchPole_integral w (fun u => f (2/chartScale u))]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne w] with z hz
  rw [switchPole_chord p w hz,chartPoint_dist_pole]

private def cutoffChord (R : ℝ) : ℝ := 2/√(1+R^2)

private theorem cutoff_order {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    cutoffChord R ≤ cutoffChord r ↔ r ≤ R := by
  have a : 0 < √(1+r^2) := sqrt_pos.mpr (by positivity)
  have b : 0 < √(1+R^2) := sqrt_pos.mpr (by positivity)
  rw [cutoffChord,cutoffChord,div_le_div_iff₀ b a]
  constructor <;> intro h
  · by_contra! e
    have : √(1+R^2) < √(1+r^2) := sqrt_lt_sqrt (by positivity) (by nlinarith [sq_lt_sq' (by linarith : -r < R) e])
    linarith
  · have : √(1+r^2) ≤ √(1+R^2) := sqrt_le_sqrt (by nlinarith [sq_le_sq' (by linarith : -R ≤ r) h])
    linarith

private theorem radial_cutoff_primitive (R : ℝ) (hR : 0 ≤ R) :
    (∫ r in (0:ℝ)..R, r^3/(1+r^2)^2) =
      log (1+R^2)/2 + 1/(2*(1+R^2)) - 1/2 := by
  let F (r : ℝ) := log (1+r^2)/2 + 1/(2*(1+r^2))
  have hd (r : ℝ) : HasDerivAt F (r^3/(1+r^2)^2) r := by
    have h : HasDerivAt (fun t : ℝ => 1+t^2) (2*r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add 1
    have h0 : 1+r^2 ≠ 0 := by positivity
    apply (((h.log h0).div_const 2).add ((hasDerivAt_const r 1).div (h.const_mul 2) (by dsimp; positivity))).congr_deriv
    field_simp [h0]
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((show Continuous (fun r : ℝ => r^3/(1+r^2)^2) by
      exact (continuous_id.pow 3).div ((continuous_const.add (continuous_id.pow 2)).pow 2)
        (fun r => (show (1+r^2)^2 ≠ 0 by positivity))).intervalIntegrable ..)]
  simp [F]

/-- The excised self-energy on the unit sphere, with true surface area and
the physical tangential gradient. The variable R parameterizes its chord cutoff. -/
theorem spherical_pole_cutoff (p x : Point) {R : ℝ} (hR : 0 ≤ R) :
    (∫ y, if 2/√(1+R^2) ≤ dist y x then ‖poleGradient x y‖^2 else 0 ∂sphereArea p) =
      2*π*(log (1+R^2)/2 + 1/(2*(1+R^2)) - 1/2) := by
  let ε := cutoffChord R
  let f (t : ℝ) := if ε ≤ t then (t^2)⁻¹ - 1/4 else 0
  have he : 0 < ε := by dsimp [ε,cutoffChord]; positivity
  have heq (y : Point) : (if ε ≤ dist y x then ‖poleGradient x y‖^2 else 0) = f (dist y x) := by
    by_cases h : ε ≤ dist y x
    · simp [f,h,poleGradient_norm_sq (dist_pos.mp (he.trans_le h))]
    · simp [f,h]
  change (∫ y, if ε ≤ dist y x then ‖poleGradient x y‖^2 else 0 ∂sphereArea p) = _
  simp_rw [heq]
  rw [radial_kernel_area p x f (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)]
  let g (r : ℝ) := (2/(1+r^2))^2 * f (cutoffChord r)
  change (∫ z : ℂ, g ‖z‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) g]
  have hm : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by simp [Measure.real]
  simp only [Complex.finrank_real_complex,hm,smul_eq_mul]
  have eq : (∫ r in Ioi (0:ℝ), r^(2-1) * g r) =
      ∫ r in (0:ℝ)..R, r^3/(1+r^2)^2 := by
    calc
      _ = ∫ r in Ioi (0:ℝ), (Iic R).indicator (fun r => r^3/(1+r^2)^2) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only [g,f,ε]
        simp only [cutoff_order hr.le hR]
        by_cases h : r ≤ R
        · rw [if_pos h,Set.indicator_of_mem (show r ∈ Iic R from h)]
          simp only [cutoffChord,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)]
          field_simp
          <;> ring
        · simp [h,Set.indicator_of_notMem (show r ∉ Iic R from h)]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,intervalIntegral.integral_of_le hR]
  rw [eq,radial_cutoff_primitive R hR]
  norm_num
  <;> ring

end SphericalLogEnergy
