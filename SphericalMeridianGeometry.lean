/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalAreaIntrinsic

noncomputable section
open Set Filter MeasureTheory Real Complex
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

private theorem chartPoint_vector (p : Point) (z : ℂ) :
    (chartPoint p z : Space) = (2/(1+‖z‖^2)) • (tangentPlane p z : Space) +
      ((‖z‖^2-1)/(1+‖z‖^2)) • (p:Space) := by
  rw [chartPoint,stereoInvFun_apply]
  simp only [Submodule.coe_smul,norm_smul,Real.norm_ofNat,LinearIsometryEquiv.norm_map]
  have h : 0 < 1+‖z‖^2 := by positivity
  match_scalars <;> field_simp <;> ring

/-- The outward stereographic ray in physical three-dimensional coordinates. -/
def meridianPoint (p : Point) (u : ℂ) (r : ℝ) := oppositeChart p (r • u)

private theorem meridian_vector (p : Point) {u : ℂ} (hu : ‖u‖=1) {r : ℝ} (hr : 0 < r) :
    (meridianPoint p u r : Space) =
      (2*r/(1+r^2)) • (tangentPlane p u⁻¹ : Space) + ((1-r^2)/(1+r^2)) • (p:Space) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have he : (r • u)⁻¹ = r⁻¹ • u⁻¹ := by simp [Complex.real_smul,mul_comm]
  rw [meridianPoint,oppositeChart,if_neg (smul_ne_zero hr.ne' hu0),he,chartPoint_vector]
  simp only [map_smul,Submodule.coe_smul,norm_smul,Real.norm_eq_abs,norm_inv,hu,inv_one,mul_one,
    abs_of_pos (inv_pos.mpr hr)]
  have h : 0 < 1+r^2 := by positivity
  match_scalars <;> field_simp <;> ring_nf <;> simp [abs_of_pos hr] <;> ring

/-- Euclidean velocity of the physical stereographic meridian. -/
def meridianVelocity (p : Point) (u : ℂ) (r : ℝ) : Space :=
  (2*(1-r^2)/(1+r^2)^2) • (tangentPlane p u⁻¹ : Space) +
    (-4*r/(1+r^2)^2) • (p:Space)

theorem meridian_hasDerivAt (p : Point) {u : ℂ} (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) :
    HasDerivAt (fun t => (meridianPoint p u t : Space)) (meridianVelocity p u r) r := by
  have hden : 1+r^2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun t : ℝ => 1+t^2) (2*r) r := by simpa using ((hasDerivAt_id r).pow 2).const_add 1
  have ha := (((hasDerivAt_id r).const_mul 2).div hd hden).smul_const (tangentPlane p u⁻¹ : Space)
  have hb := ((((hasDerivAt_id r).pow 2).const_sub 1).div hd hden).smul_const (p:Space)
  apply ((ha.add hb).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hr] with t ht using meridian_vector p hu ht
  · dsimp [meridianVelocity]
    match_scalars <;> field_simp <;> ring

/-- Multiplying the physical gradient by the polar area Jacobian gives the
weighted meridian derivative. The identity is vector-valued in the ambient space. -/
theorem meridian_gradient_flux (p : Point) {u : ℂ} (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) :
    (r*chartAreaDensity (r • u)) • poleGradient p (meridianPoint p u r) =
      -(1+r^2)⁻¹ • meridianVelocity p u r := by
  let y := meridianPoint p u r
  have hd : dist y p = (2*r)/√(1+r^2) := by
    calc dist y p = dist (chartPoint p (r • u)) (chartPoint p 0) := by
           simpa only [y,meridianPoint,oppositeChart_zero] using oppositeChart_dist p (r • u) 0
         _ = _ := by
           rw [chartPoint_dist]
           simp [chartScale,norm_smul,hu,abs_of_pos hr]
           ring
  have he : dist y p^2 = 4*r^2/(1+r^2) := by rw [hd,div_pow,Real.sq_sqrt (by positivity)]; ring
  have hip : ⟪(y:Space),(p:Space)⟫_ℝ = (1-r^2)/(1+r^2) := by
    have h := spherical_chord_sq p y
    rw [he] at h
    field_simp at h ⊢
    linarith
  change (r*chartAreaDensity (r • u)) • ((dist y p^2)⁻¹ • ((p:Space)-⟪(y:Space),(p:Space)⟫_ℝ • (y:Space))) = _
  rw [he,hip,show (y:Space) = _ from meridian_vector p hu hr]
  simp only [chartAreaDensity,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,meridianVelocity]
  have hr0 := hr.ne'
  have hp : 1+r^2 ≠ 0 := by positivity
  match_scalars <;> field_simp <;> ring

end SphericalLogEnergy
