/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeStaggeredRings
import UpperLatitudePressure
import UpperLatitudeConfiguration

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Finset

/-- Free rotations and row products both use the same one-sided physical
latitude chord scale. Row heights increase from the outer stereographic rays. -/
def heightRadius (x : ℝ) := latitudeRadius (1-x)
def meanChord (x y : ℝ) := 2*sqrt (1-x)*sqrt y

theorem site_norm {n : ℕ} (hn : 0<n) (j a : ℕ) {R : ℝ} (hR : 0<R) :
    ‖staggeredSite n j a R‖ = R := by
  rw [staggeredSite,norm_mul,norm_pow,(fullTurn_primitive hn).norm'_eq_one hn.ne',one_pow,one_mul,center_norm hn j hR]

private theorem radius_pos {x : ℝ} (hx : 0<x) (hx' : x<1) : 0 < heightRadius x :=
  latitudeRadius_pos (by linarith) (by linarith)

private theorem log_heightRadius {x : ℝ} (hx : 0<x) (hx' : x<1) :
    log (heightRadius x) = -logLatitude x := by
  rw [heightRadius,log_latitudeRadius (by linarith) (by linarith),logLatitude,logLatitude,sub_sub_cancel]; ring

theorem heightRadius_strict {x y : ℝ} (hx : 0<x) (hxy : x<y) (hy : y<1) : heightRadius y < heightRadius x := by
  apply (log_lt_log_iff (radius_pos (hx.trans hxy) hy) (radius_pos hx (hxy.trans hy))).mp
  rw [log_heightRadius hx (hxy.trans hy),log_heightRadius (hx.trans hxy) hy,neg_lt_neg_iff,logLatitude,logLatitude]
  linarith [log_lt_log hx hxy,log_lt_log (sub_pos.mpr hy) (show 1-y<1-x by linarith)]

private theorem scale_from_norm {x : ℝ} (hx : 0<x) (hx' : x<1) {w : ℂ} (hw : ‖w‖=heightRadius x) :
    chartScale w = (sqrt x)⁻¹ := by
  have h := latitude_chartScale (x:=1-x) (sub_pos.mpr hx') (by linarith : 1-x<1) (u:=(1:ℂ)) (by simp)
  simp only [mul_one,sub_sub_cancel] at h
  rw [←h]
  simp only [chartScale,hw,Complex.norm_real,Real.norm_eq_abs]
  change sqrt (1+heightRadius x^2) = sqrt (1+|heightRadius x|^2)
  rw [abs_of_pos (radius_pos hx hx')]

theorem meanChord_pos {x y : ℝ} (hx : x<1) (hy : 0<y) : 0 < meanChord x y :=
  mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr (sub_pos.mpr hx))) (sqrt_pos.mpr hy)

theorem height_chord_scale {x y : ℝ} (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1)
    {w z : ℂ} (hw : ‖w‖=heightRadius x) (hz : ‖z‖=heightRadius y) :
    2/(chartScale w*chartScale z)*heightRadius x = meanChord x y := by
  rw [scale_from_norm hx hx' hw,scale_from_norm hy hy' hz,heightRadius,latitudeRadius,sub_sub_cancel,meanChord]
  field_simp [(sqrt_pos.mpr hx).ne',(sqrt_pos.mpr hy).ne'] <;> ring

def site {n : ℕ} (row : ℕ) (x : ℝ) (a : Fin n) : ℂ := staggeredSite n row a.val (heightRadius x)

theorem site_injective {n : ℕ} (hn : 0<n) (row : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    Function.Injective (site (n:=n) row x) := by
  intro a b same
  have cen : staggeredCenter n row (heightRadius x) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [center_norm hn row (radius_pos hx hx')]; exact (radius_pos hx hx').ne')
  exact Fin.ext ((fullTurn_primitive hn).pow_inj a.isLt b.isLt (mul_right_cancel₀ cen same))

theorem site_self_energy {n : ℕ} (hn : 0<n) (p : Point) (row : ℕ) {x : ℝ} (hx : 0<x) (hx' : x<1)
    (a : Fin n) : ∑ b : Fin n, -log (dist (chartPoint p (site row x a)) (chartPoint p (site row x b))) =
      -log (n:ℝ) - (n-1:ℕ)*log (meanChord x x) := by
  let z := staggeredCenter n row (heightRadius x)
  have hz : ‖z‖=heightRadius x := center_norm hn row (radius_pos hx hx')
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ (radius_pos hx hx').ne')
  have h := same_ring_energy hn p nz a
  rw [hz,height_chord_scale hx hx' hx hx' hz hz] at h
  exact (Fin.sum_univ_eq_sum_range (fun b => -log (dist (ringPoint p z (fullTurn n) a.val) (ringPoint p z (fullTurn n) b))) n).trans h

/-- The row pressure is an exact equality for the finite point array. -/
theorem site_cross_energy {n : ℕ} (hn : 0<n) (p : Point) (j d : ℕ) {x y : ℝ}
    (hx : 0<x) (hxy : x<y) (hy : y<1) (a : Fin n) :
    ∑ b : Fin n, -log (dist (chartPoint p (site j x a)) (chartPoint p (site (j+d) y b))) =
      -(n:ℝ)*log (meanChord x y) - log (1-(-1:ℝ)^d*exp (-(n:ℝ)*(logLatitude y-logLatitude x))) := by
  let R := heightRadius x
  let r := heightRadius y
  have x1 := hxy.trans hy
  have y0 := hx.trans hxy
  have r0 : 0<r := radius_pos y0 hy
  have R0 : 0<R := radius_pos hx x1
  have lt : r<R := heightRadius_strict hx hxy hy
  let w := staggeredSite n j a.val R
  let z := staggeredCenter n (j+d) r
  let f (b : ℕ) := dist (chartPoint p w) (ringPoint p z (fullTurn n) b)
  have prod := staggered_cross_product hn p j a.val d r0 lt
  change (∏ b ∈ range n, f b) = (2/(chartScale w*chartScale z)*R)^n*(1-(-1:ℝ)^d*(r/R)^n) at prod
  rw [height_chord_scale hx x1 y0 hy (site_norm hn j a.val R0) (center_norm hn (j+d) r0)] at prod
  have rat : (r/R)^n = exp (-(n:ℝ)*(logLatitude y-logLatitude x)) := by
    rw [←exp_log (pow_pos (div_pos r0 R0) n),log_pow,log_div r0.ne' R0.ne',
      log_heightRadius y0 hy,log_heightRadius hx x1]
    congr 1; ring
  have factor : 0<1-(-1:ℝ)^d*(r/R)^n := by
    have e : (-1:ℝ)^d ≤ 1 := (le_abs_self _).trans_eq (by simp)
    have H := mul_le_mul_of_nonneg_right e (pow_nonneg (div_pos r0 R0).le n)
    have small := pow_lt_one₀ (div_pos r0 R0).le ((div_lt_one R0).mpr lt) hn.ne'
    linarith
  have base := meanChord_pos x1 y0
  have pos : 0 < ∏ b ∈ range n, f b := prod.symm ▸ mul_pos (pow_pos base _) factor
  have logs := congrArg log prod
  rw [log_prod (prod_ne_zero_iff.mp pos.ne'),log_mul (pow_pos base _).ne' factor.ne',log_pow,rat] at logs
  change ∑ b : Fin n, -log (f b.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun b => -log (f b)) n,sum_neg_distrib,logs]; ring

end SphericalLogEnergy.Latitude
