/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolarHarmonicBounds
import VertexCalibration
import ThetaEdgeTrace

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Metric Set Triangular Filter Topology

private theorem clip_pos : 0<clipRadius := by linarith [radius_enclosure.1]
private theorem inr_bounds : (0.53:ℝ)< inradius ∧ inradius<0.54 := by
  have h : inradius^2=3*clipRadius^2/4 := by
    rw [inradius,spacing,div_pow,sq_sqrt (by positivity),clipRadius_sq,radiusSq]; ring
  have hd : 0< inradius := by unfold inradius spacing; positivity
  rw [clipRadius_sq] at h
  constructor <;> nlinarith [radiusSq_bounds.1,radiusSq_bounds.2]

theorem coarse_coreShift : |coreShift| ≤ 2 := by
  have h := coreShift_enclosed
  norm_num [Archive.Endpoints.contains,Archive.CBounds] at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem coarse_edgePoint {r : ℝ} (hr : 1/sqrt π/2 ≤ r) (hR : r ≤ clipRadius) :
    (7/100:ℝ) ≤ ‖edgePoint r‖ ∧ ‖edgePoint r‖ ≤ clipRadius := by
  have h₀ : 0.282 ≤ r := by linarith [separation_radius_lower.trans hr]
  have hd := inr_bounds
  by_cases h : inradius ≤ r
  · have he : ‖(⟨inradius,sqrt (r^2-inradius^2)⟩:ℂ)‖ = r := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp
      rw [Complex.sq_norm,Complex.normSq_apply]
      change inradius*inradius+sqrt (r^2-inradius^2)*sqrt (r^2-inradius^2)=r^2
      rw [mul_self_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤r+inradius)])]
      ring
    rw [edgePoint,if_pos h,he]
    exact ⟨by linarith,hR⟩
  · have hy : 0 ≤ inradius^2-r^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ inradius-r) (by linarith : 0 ≤ inradius+r)]
    have hsmall : sqrt (inradius^2-r^2) ≤ inradius-7/100 := by
      apply sqrt_le_iff.mpr ⟨by linarith,?_⟩
      nlinarith [sq_nonneg (r-0.282)]
    rw [edgePoint,if_neg h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact ⟨by linarith,by linarith [sqrt_nonneg (inradius^2-r^2),radius_enclosure.1]⟩

private theorem continuation {r : ℝ} :
    edgeTrace r = thetaPotential (edgePoint r)-vertexValue-
      (if inradius≤r then 0 else π*(inradius^2-r^2)) := by
  by_cases h : inradius≤r <;> simp [edgeTrace,edgePoint,referenceEdge,h] <;> ring

/-- Uniform value bound on the physical continued edge, including radii below the inradius. -/
theorem coarse_edgeTrace {r : ℝ} (hr : 1/sqrt π/2 ≤ r) (hR : r ≤ clipRadius) :
    |edgeTrace r| ≤ 20 := by
  let z := edgePoint r
  have h := coarse_edgePoint hr hR
  have hz : 0<‖z‖ := by linarith [h.1]
  have hz₁ : ‖z‖ ≤ 1 := h.2.trans (by linarith [radius_enclosure.2])
  have hi : ‖z‖⁻¹ ≤ 15 := (inv_le_comm₀ hz (by norm_num)).mpr (by linarith [h.1])
  have hl : 0 ≤ -log ‖z‖ ∧ -log ‖z‖ ≤ 14 := by
    refine ⟨neg_nonneg.mpr (log_nonpos hz.le hz₁),?_⟩
    rw [← log_inv]
    linarith [log_le_sub_one_of_pos (inv_pos.mpr hz)]
  have hq : 0 ≤ π*‖z‖^2/2 ∧ π*‖z‖^2/2 ≤ 1 := by
    have hr' : ‖z‖^2 ≤ clipRadius^2 := (sq_le_sq₀ (norm_nonneg _) clip_pos.le).mpr h.2
    rw [clipRadius_sq] at hr'
    refine ⟨by positivity,?_⟩
    nlinarith [mul_le_mul pi_lt_d2.le (hr'.trans radiusSq_bounds.2.le) (sq_nonneg _) (by norm_num)]
  have hh := (Complex.abs_re_le_norm (harmonicField z)).trans (harmonicField_norm h.2)
  have hc := abs_le.mp coarse_coreShift
  have hv := abs_le.mp hh
  have he := thetaPotential_in_clip h.2 (norm_pos_iff.mp hz)
  rw [continuation,show edgePoint r=z by rfl,he]
  change |(etaConstant-log ‖z‖+π*‖z‖^2/2+(harmonicField z).re)-vertexValue-
    (if inradius≤r then 0 else π*(inradius^2-r^2))| ≤ 20
  unfold coreShift at hc
  have hd := inr_bounds
  have hr' : 0<r := lt_of_lt_of_le (by positivity) hr
  by_cases hcut : inradius≤r
  · rw [if_pos hcut]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [if_neg hcut]
    have hs : 0 ≤ inradius^2-r^2 := by nlinarith [mul_nonneg (by linarith : 0≤ inradius-r) (by linarith : 0≤ inradius+r)]
    have hs' : inradius^2-r^2 ≤ 0.3 := by nlinarith [sq_nonneg r,mul_nonneg (by linarith : 0≤0.54-inradius) (by linarith : 0≤0.54+inradius)]
    have hp := mul_le_mul pi_lt_d2.le hs' hs (by norm_num)
    exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg pi_pos.le hs]⟩

theorem harmonics_curve_slope {d m w x dr da : ℝ} (ha : Admissible d m w)
    (hw : 0<w) {r a : ℝ → ℝ} (hr : HasDerivAt r dr x) (hang : HasDerivAt a da x)
    (hx : |r x|<clipRadius) :
    ∃ v, HasDerivAt (fun t => harmonics (r t) ((a t-m)/w) w) v x ∧
      |v| ≤ (11*|dr|+(6*w/π)*|r x| *|da|)/clipRadius := by
  let A := 6*w/π
  have hA := harmonic_width ha
  have hAs : A^2 ≤ 5 := by dsimp [A]; nlinarith [mul_nonneg hA.1 (sub_nonneg.mpr hA.2)]
  have hB : |1-A^2| ≤ 6 := abs_le.mpr ⟨by linarith,by nlinarith only [sq_nonneg A]⟩
  let t (u : ℝ) := π*((a u-m)/w)/6
  have ht : HasDerivAt t (π*(da/w)/6) x := (((hang.sub_const m).div_const w).const_mul π).div_const 6
  obtain ⟨v,hv,hvb⟩ := polar_slope hr (hasDerivAt_const x (π/6)) hx
  obtain ⟨y,hy,hyb⟩ := polar_slope hr ht hx
  simp only [abs_zero,mul_zero,add_zero] at hvb
  refine ⟨(1-A^2)*v+A^2*y,?_,?_⟩
  · apply ((hv.const_mul (1-A^2)).add (hy.const_mul (A^2))).congr_of_eventuallyEq
    filter_upwards [(continuous_abs.continuousAt.comp hr.continuousAt).preimage_mem_nhds (Iio_mem_nhds hx)] with u hu
    exact harmonics_polar (le_of_lt hu) _ _
  · have h₁ := mul_le_mul hB hvb (abs_nonneg v) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left hyb (sq_nonneg A)
    have he : A^2*|π*(da/w)/6| = A*|da| := by
      rw [abs_div,abs_mul,abs_div,abs_of_pos pi_pos,abs_of_pos hw,abs_of_pos (by norm_num : (0:ℝ)<6)]
      unfold A
      field_simp [hw.ne',pi_ne_zero] <;> ring
    have hu := (abs_add_le ((1-A^2)*v) (A^2*y))
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg A)] at hu
    have h₃ := mul_le_mul_of_nonneg_right hAs (abs_nonneg dr)
    apply (hu.trans (add_le_add h₁ h₂)).trans
    have H : 6*(1/clipRadius*|dr|)+A^2*(1/clipRadius*(|dr|+|r x| *|π*(da/w)/6|)) =
        (6*|dr|+A^2*|dr|+|r x| *(A^2*|π*(da/w)/6|))/clipRadius := by ring
    rw [H,he]
    apply div_le_div_of_nonneg_right _ clip_pos.le
    change _ ≤ 11*|dr|+A*|r x| *|da|
    linarith only [h₃]

end SphericalLogEnergy.Sector
