/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphereChart
import SectorBounds

noncomputable section

namespace SphericalLogEnergy

open Real
open scoped InnerProductSpace

@[simp] theorem chartScale_zero : chartScale 0 = 1 := by simp [chartScale]

theorem one_le_chartScale (z : ℂ) : 1 ≤ chartScale z := le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z‖])

theorem chord_dist_sq (p : Point) (z w : ℂ) : dist (chartPoint p z) (chartPoint p w)^2 =
    4 * ‖z-w‖^2 / ((1+‖z‖^2)*(1+‖w‖^2)) := by
  rw [chartPoint_dist, mul_pow, div_pow, mul_pow, chartScale_sq, chartScale_sq]
  ring

def gnomonic (ρ : ℝ) (z : ℂ) : ℂ := (2*ρ / (1-‖z‖^2)) • z

def effectiveSite (ρ : ℝ) (w : ℂ) : ℂ := (2*ρ) • w

theorem gnomonic_bisector (p : Point) {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℂ) :
    dist (chartPoint p z) (chartPoint p 0) ≤ dist (chartPoint p z) (chartPoint p w) ↔
    2 * ⟪gnomonic ρ z, effectiveSite ρ w⟫_ℝ ≤ ‖effectiveSite ρ w‖^2 := by
  have hz' : 0 < 1-‖z‖^2 := by nlinarith [sq_nonneg (1-‖z‖), mul_pos (sub_pos.mpr hz) (by positivity : 0 < 1+‖z‖)]
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, chord_dist_sq, chord_dist_sq]
  simp only [sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one,
    gnomonic, effectiveSite, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (show 0 < 2*ρ by linarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity), norm_sub_sq_real]
  have hc : 0 < 1+‖z‖^2 := by positivity
  have h1 : 4 * ‖z‖^2 * ((1+‖z‖^2)*(1+‖w‖^2)) ≤
      4 * (‖z‖^2-2*⟪z,w⟫_ℝ+‖w‖^2)*(1+‖z‖^2) ↔
      2*⟪z,w⟫_ℝ ≤ (1-‖z‖^2)*‖w‖^2 := by
    rw [show 4*‖z‖^2*((1+‖z‖^2)*(1+‖w‖^2)) = (4*‖z‖^2*(1+‖w‖^2))*(1+‖z‖^2) by ring,
      mul_le_mul_iff_left₀ hc]
    constructor <;> intro h <;> linarith
  rw [h1]
  field_simp [hz'.ne']

theorem antipodal_bisector (p : Point) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dist (chartPoint p z) (chartPoint p 0) ≤ dist (chartPoint p z) p := by
  rw [chartPoint_dist, chartPoint_dist_pole, chartScale_zero, mul_one, sub_zero]
  simpa using mul_le_mul_of_nonneg_left hz (div_nonneg (by norm_num) (chartScale_pos z).le)

theorem effective_separation {N : ℕ} (hn : 0 < N) (p : Point) {z w : ℂ}
    (h : 2/sqrt N ≤ dist (chartPoint p z) (chartPoint p w)) :
    1/sqrt π ≤ dist (effectiveSite (densityScale N) z) (effectiveSite (densityScale N) w) := by
  have hs := mul_le_mul (one_le_chartScale z) (one_le_chartScale w) (by norm_num) (chartScale_pos z).le
  have hch := chartPoint_dist p z w
  have hle : dist (chartPoint p z) (chartPoint p w) ≤ 2*‖z-w‖ := by
    rw [hch]
    gcongr
    exact div_le_self (by norm_num) (by simpa using hs)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hρ : 0 < densityScale N := sqrt_pos.mpr (by positivity)
  rw [effectiveSite, effectiveSite, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < 2*densityScale N by linarith)]
  have hh := mul_le_mul_of_nonneg_left (h.trans hle) hρ.le
  have hconst : densityScale N * (2/sqrt N) = 1/sqrt π := by
    rw [densityScale, sqrt_div hn'.le, sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
    field_simp
  linarith

/-- At the lower endpoint of a facet, the third site has coordinates
(d+u,-v), v>0. Equidistance gives the circumcenter equation below. -/
theorem voronoi_endpoint {σ d u v t : ℝ} (hs : 0 < σ) (hv : 0 < v) (hd : 0 < d)
    (leftDisk : σ^2 ≤ (d+u)^2+v^2) (rightDisk : σ^2 ≤ (d-u)^2+v^2)
    (circumcenter : 2*v*t = d^2-u^2-v^2) :
    σ^2 * (1 + t / sqrt (d^2+t^2)) ≤ 2*d^2 := by
  let a := sqrt ((d+u)^2+v^2)
  let b := sqrt ((d-u)^2+v^2)
  let L := sqrt (d^2+t^2)
  have ha : a^2 = (d+u)^2+v^2 := sq_sqrt (by positivity)
  have hb : b^2 = (d-u)^2+v^2 := sq_sqrt (by positivity)
  have hL : L^2 = d^2+t^2 := sq_sqrt (by positivity)
  have hLpos : 0 < L := sqrt_pos.mpr (by positivity)
  have hab : a*b = 2*v*L := by
    apply (sq_eq_sq₀ (by dsimp [a,b]; positivity) (by positivity)).mp
    rw [mul_pow, ha, hb, mul_pow, hL]
    nlinarith only [congrArg (fun x : ℝ => x^2) circumcenter]
  have hablo := mul_le_mul (le_sqrt_of_sq_le leftDisk) (le_sqrt_of_sq_le rightDisk)
    hs.le (sqrt_nonneg _)
  change σ*σ ≤ a*b at hablo
  have ht : 0 ≤ 1+t/L := by
    have h := neg_le_abs t
    have htL : |t| ≤ L := le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg d])
    have : -1 ≤ t/L := (le_div_iff₀ hLpos).mpr (by linarith)
    linarith
  change σ^2 * (1+t/L) ≤ _
  apply (mul_le_mul_of_nonneg_right (by linarith : σ^2 ≤ a*b) ht).trans
  rw [mul_add, mul_one, show a*b*(t/L) = 2*v*t by rw [hab]; field_simp]
  nlinarith [sq_nonneg (a-b)]

/-- At a clipping endpoint t/L = -sqrt(1-(d/R)^2). Rationalizing the
square root supplies the same inequality without a one-dimensional grid. -/
theorem clipping_endpoint {σ d R : ℝ} (hR : 0 < R) (hd : d^2 ≤ R^2)
    (hs : σ^2 ≤ 2*R^2) : σ^2 * (1 - sqrt (1 - d^2 / R^2)) ≤ 2*d^2 := by
  let x := d^2 / R^2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity)).mpr hd
  have ht := sq_sqrt (sub_nonneg.mpr hx')
  have hq : 1-x ≤ sqrt (1-x) := by
    have h1 : sqrt (1-x) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [mul_nonneg (sqrt_nonneg (1-x)) (sub_nonneg.mpr h1)]
  change σ^2 * (1-sqrt (1-x)) ≤ _
  calc
    _ ≤ σ^2 * x := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ (2*R^2)*x := mul_le_mul_of_nonneg_right hs hx
    _ = _ := by dsimp [x]; field_simp


private theorem endpoint_sine {d θ : ℝ} (hd : 0 < d) (hc : 0 < cos θ) :
    d*tan θ / sqrt (d^2+(d*tan θ)^2) = sin θ := by
  have h : sqrt (d^2+(d*tan θ)^2) = d / cos θ := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg hd.le hc.le)).mp
    rw [sq_sqrt (by positivity), tan_eq_sin_div_cos]
    field_simp
    nlinarith only [sin_sq_add_cos_sq θ, congrArg (fun a : ℝ => d^2*a) (sin_sq_add_cos_sq θ)]
  rw [h, tan_eq_sin_div_cos]
  field_simp

/-- The two sources of a lower facet endpoint, expressed in coordinates
with the bisector vertical and the site at the origin. -/
inductive FacetEndpoint (d θ : ℝ) : Prop
  | vertex (u v : ℝ) (above : 0 < v)
      (leftDisk : (1/sqrt π)^2 ≤ (d+u)^2+v^2)
      (rightDisk : (1/sqrt π)^2 ≤ (d-u)^2+v^2)
      (bisector : 2*v*(d*tan θ) = d^2-u^2-v^2)
  | clip (lower : sin θ ≤ 0) (touches : d = clipRadius*cos θ)

theorem FacetEndpoint.admissibility {d θ : ℝ} (he : FacetEndpoint d θ) (hd : 0 < d)
    (hc : 0 < cos θ) : (1+sin θ)/(2*π) ≤ d^2 := by
  have hs : (1/sqrt π)^2 = 1/π := by rw [div_pow, sq_sqrt pi_pos.le, one_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  cases he with
  | vertex u v hv hl hr hb =>
    have h := voronoi_endpoint (by positivity : 0 < 1/sqrt π) hv hd hl hr hb
    rw [endpoint_sine hd hc, hs] at h
    field_simp at h
    linarith
  | clip hlo d_eq =>
    have hR : 0 < clipRadius := by linarith [Sector.radius_enclosure.1]
    have hcos : d^2/clipRadius^2 = cos θ^2 := by rw [d_eq, mul_pow]; field_simp
    have hsin : sqrt (1-d^2/clipRadius^2) = -sin θ := by
      rw [hcos, ← sin_sq, sqrt_sq_eq_abs, abs_of_nonpos hlo]
    have hmax : d^2 ≤ clipRadius^2 := by
      rw [d_eq, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (sin θ)])
    have hπR : (1/sqrt π)^2 ≤ 2*clipRadius^2 := by
      rw [hs, clipRadius_sq, div_le_iff₀ pi_pos]
      nlinarith [radiusSq_bounds.1, mul_le_mul_of_nonneg_left pi_gt_three.le (le_of_lt (by linarith [radiusSq_bounds.1] : 0 < radiusSq))]
    have h := clipping_endpoint hR hmax hπR
    rw [hs, hsin, sub_neg_eq_add] at h
    field_simp at h
    linarith

theorem admissible_of_facet {d m w : ℝ} (hd : 1/sqrt π/2 ≤ d) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (ha : m+w < π/2) (hr : d ≤ clipRadius*cos (m+w)) (he : FacetEndpoint d (m-w)) :
    Sector.Admissible d m w := by
  refine ⟨hd, hm, hw, ha, hr, he.admissibility (lt_of_lt_of_le (by positivity) hd) ?_⟩
  apply cos_pos_of_mem_Ioo
  constructor <;> linarith

end SphericalLogEnergy
