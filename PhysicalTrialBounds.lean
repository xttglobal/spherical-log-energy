/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CoarseTrialBounds
import VertexDerivative

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Filter Topology

private theorem clip_pos : 0 < clipRadius := by linarith [radius_enclosure.1]

theorem sectorLength_bounds {d m w θ : ℝ} (ha : Admissible d m w)
    (ht : θ ∈ Icc (m-w) (m+w)) :
    0 < cos θ ∧ d ≤ sectorLength d θ ∧ sectorLength d θ ≤ clipRadius := by
  have hab : |θ| ≤ m+w := abs_le.mpr ⟨by linarith [ht.1,ha.midpoint],ht.2⟩
  have hc : cos (m+w) ≤ cos θ := by
    simpa only [cos_abs] using cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [ha.angle,pi_pos]) hab
  have hcos := (cos_pos_of_mem_Ioo (show m+w ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ha.midpoint,ha.width,pi_pos],ha.angle⟩)).trans_le hc
  have hd : 0 ≤ d := (by positivity : 0≤1/sqrt π/2).trans ha.distance
  refine ⟨hcos,(le_div_iff₀ hcos).mpr ?_,(div_le_iff₀ hcos).mpr ?_⟩
  · exact mul_le_of_le_one_right hd (cos_le_one θ)
  · exact ha.clipped.trans (mul_le_mul_of_nonneg_left hc clip_pos.le)

theorem singularRadial_bound {r : ℝ} (hr : 0<r) (hR : r≤clipRadius) :
    |singularRadial r| ≤ -log r+1 := by
  have hl := log_nonpos hr.le (hR.trans (by linarith [radius_enclosure.2]))
  have hq := (sq_le_sq₀ hr.le clip_pos.le).mpr hR
  rw [clipRadius_sq] at hq
  have hp := mul_le_mul pi_lt_d2.le (hq.trans radiusSq_bounds.2.le) (sq_nonneg r) (by norm_num)
  unfold singularRadial
  rw [abs_of_nonneg (by nlinarith [mul_nonneg pi_pos.le (sq_nonneg r)] : 0 ≤ -log r+π*r^2/2)]
  linarith

def boundaryCorrection (d m w θ : ℝ) :=
  let L := sectorLength d θ
  edgeTrace L-singularRadial L-coreShift-harmonics L ((θ-m)/w) w

theorem boundaryCorrection_bound {d m w θ : ℝ} (ha : Admissible d m w) (ht : θ ∈ Icc (m-w) (m+w)) :
    |boundaryCorrection d m w θ| ≤ 30 := by
  let L := sectorLength d θ
  obtain ⟨_,hd,hR⟩ := sectorLength_bounds ha ht
  have hlo : (0.282:ℝ) ≤ L := by linarith [separation_radius_lower.trans (ha.distance.trans hd)]
  have hL : 0 < L := by linarith
  have hi : L⁻¹ ≤ 4 := (inv_le_comm₀ hL (by norm_num)).mpr (by linarith)
  have hlog : -log L ≤ 3 := by rw [← log_inv]; linarith [log_le_sub_one_of_pos (inv_pos.mpr hL)]
  have hq := singularRadial_bound hL hR
  have he := coarse_edgeTrace (ha.distance.trans hd) hR
  have hH := harmonics_value_bound ha (show |L| ≤ clipRadius by rwa [abs_of_pos hL]) ((θ-m)/w)
  change |edgeTrace L-singularRadial L-coreShift-harmonics L ((θ-m)/w) w| ≤ 30
  apply (abs_sub ..).trans
  linarith only [abs_sub (edgeTrace L-singularRadial L) coreShift,abs_sub (edgeTrace L) (singularRadial L),
    he,hq,hlog,coarse_coreShift,hH]

theorem straight_trial_value_bound {d m w r θ : ℝ} (ha : Admissible d m w)
    (ht : θ ∈ Icc (m-w) (m+w)) (hr : 0<r) (hrL : r≤sectorLength d θ) :
    |trial d m w r θ| ≤ -log r+36 := by
  let L := sectorLength d θ
  have hL : 0 < L := hr.trans_le hrL
  have hR := hrL.trans (sectorLength_bounds ha ht).2.2
  have ht' : (r/L)^2 ≤ 1 := pow_le_one₀ (div_nonneg hr.le hL.le) ((div_le_one hL).mpr hrL)
  have hh := harmonics_value_bound ha (show |r|≤clipRadius by rwa [abs_of_pos hr]) ((θ-m)/w)
  have hb := mul_le_mul ht' (boundaryCorrection_bound ha ht) (abs_nonneg _) (by norm_num)
  change |singularRadial r+(coreShift+harmonics r ((θ-m)/w) w+(r/L)^2*boundaryCorrection d m w θ)| ≤ _
  apply (abs_add_le ..).trans
  have h := abs_add_le (coreShift+harmonics r ((θ-m)/w) w) ((r/L)^2*boundaryCorrection d m w θ)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (r/L))] at h
  linarith only [h,abs_add_le coreShift (harmonics r ((θ-m)/w) w),hb,hh,coarse_coreShift,singularRadial_bound hr hR]

theorem circular_trial_value_bound {r : ℝ} (hr : 0<r) (hR : r≤clipRadius) :
    |vertexTrace r| ≤ -log r+36 := by
  let z := polarPoint r (π/6)
  have hn : ‖z‖ = r := (polarPoint_norm ..).trans (abs_of_pos hr)
  have hz : ‖z‖ ≤ clipRadius := hn ▸ hR
  have h := thetaPotential_in_clip hz (norm_pos_iff.mp (hn ▸ hr))
  rw [hn] at h
  change |Triangular.thetaPotential z-vertexValue| ≤ _
  rw [h]
  have hh := (Complex.abs_re_le_norm (harmonicField z)).trans (harmonicField_norm hz)
  have hw : Triangular.etaConstant-log r+π*r^2/2+(harmonicField z).re-vertexValue =
      singularRadial r+coreShift+(harmonicField z).re := by unfold singularRadial coreShift; ring
  rw [hw]
  apply (abs_add_le ..).trans
  linarith only [abs_add_le (singularRadial r) coreShift,hh,singularRadial_bound hr hR,coarse_coreShift]

end SphericalLogEnergy.Sector
