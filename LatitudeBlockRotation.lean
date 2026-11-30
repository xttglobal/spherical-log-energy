/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Separation
import LatitudeRings

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Metric Set Real

/-- Rotating a whole block preserves every internal chord. -/
theorem rotate_chord (p : Point) {u : ℂ} (hu : ‖u‖=1) (z w : ℂ) :
    dist (chartPoint p (u*z)) (chartPoint p (u*w)) = dist (chartPoint p z) (chartPoint p w) := by
  rw [chartPoint_dist,chartPoint_dist,← mul_sub]
  simp [chartScale,norm_mul,hu]

/-- A common rotation realizes at least the circular-mean distance product between two
blocks. The maximum-modulus argument treats all cross pairs simultaneously. -/
theorem rotate_block_product {ι : Type*} (s : Finset ι) (p : Point) (z w : ι → ℂ) :
    ∃ u : ℂ, ‖u‖=1 ∧
      (∏ i ∈ s,(2/(chartScale (z i)*chartScale (w i)))*‖w i‖) ≤
        ∏ i ∈ s,dist (chartPoint p (u*z i)) (chartPoint p (w i)) := by
  let F (u : ℂ) := ∏ i ∈ s,(w i-u*z i)
  have hf : Differentiable ℂ F := Differentiable.fun_finsetProd (fun i _ =>
    differentiable_const (w i) |>.sub (differentiable_id.mul_const (z i)))
  obtain ⟨u,hu,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_ball (x:=(0:ℂ)) (r:=1)) (nonempty_ball.mpr (by norm_num))
    (hf.diffContOnCl (s:=ball 0 1))
  rw [frontier_ball 0 (by norm_num : (1:ℝ) ≠ 0),mem_sphere_zero_iff_norm] at hu
  have hz : (0:ℂ) ∈ closure (ball (0:ℂ) 1) := subset_closure (mem_ball_self (by norm_num))
  have h := hm hz
  change ‖F 0‖ ≤ ‖F u‖ at h
  simp only [F,zero_mul,sub_zero,Complex.norm_prod] at h
  refine ⟨u,hu,?_⟩
  have hh (i : ι) : dist (chartPoint p (u*z i)) (chartPoint p (w i)) =
      (2/(chartScale (z i)*chartScale (w i)))*‖w i-u*z i‖ := by
    rw [chartPoint_dist,norm_sub_rev]
    simp [chartScale,norm_mul,hu]
  simp_rw [hh]
  rw [prod_mul_distrib,prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left h
  exact prod_nonneg fun i _ => div_nonneg (by norm_num) (mul_nonneg (chartScale_pos _).le (chartScale_pos _).le)

/-- The equal-area height coordinate x has stereographic radius √x/√(1−x). -/
def latitudeRadius (x : ℝ) := sqrt x/sqrt (1-x)

theorem latitudeRadius_pos {x : ℝ} (hx : 0<x) (hy : x<1) : 0 < latitudeRadius x :=
  div_pos (sqrt_pos.mpr hx) (sqrt_pos.mpr (sub_pos.mpr hy))

theorem latitude_chartScale {x : ℝ} (hx : 0<x) (hy : x<1) {u : ℂ} (hu : ‖u‖=1) :
    chartScale ((latitudeRadius x:ℂ)*u) = (sqrt (1-x))⁻¹ := by
  have h := chartScale_sq ((latitudeRadius x:ℂ)*u)
  rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (latitudeRadius_pos hx hy),
    latitudeRadius,div_pow,sq_sqrt hx.le,sq_sqrt (sub_pos.mpr hy).le] at h
  have he : (sqrt (1-x))⁻¹^2 = 1+x/(1-x) := by
    rw [inv_pow,sq_sqrt (sub_pos.mpr hy).le]
    field_simp [ne_of_gt (sub_pos.mpr hy)]
    <;> ring
  exact (sq_eq_sq₀ (chartScale_pos _).le (inv_pos.mpr (sqrt_pos.mpr (sub_pos.mpr hy))).le).mp (h.trans he.symm)

theorem cross_chord_scale {x y : ℝ} (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    2/(chartScale ((latitudeRadius x:ℂ)*u)*chartScale ((latitudeRadius y:ℂ)*v))*
      ‖(latitudeRadius y:ℂ)*v‖ = 2*sqrt y*sqrt (1-x) := by
  rw [latitude_chartScale hx hx' hu,latitude_chartScale hy hy' hv,norm_mul,hv,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (latitudeRadius_pos hy hy'),latitudeRadius]
  have h₁ := (sqrt_pos.mpr (sub_pos.mpr hx')).ne'
  have h₂ := (sqrt_pos.mpr (sub_pos.mpr hy')).ne'
  field_simp
  <;> ring

end SphericalLogEnergy.Latitude
