/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Tactic

noncomputable section

namespace SphericalLogEnergy

open Metric Submodule EuclideanGeometry
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Point := sphere (0 : Space) 1

private instance : Fact (Module.finrank ℝ Space = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def tangentPlane (p : Point) : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (p : Space))ᗮ :=
  Complex.isometryOfOrthonormal
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere p))

def chartScale (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

theorem chartScale_pos (z : ℂ) : 0 < chartScale z := by unfold chartScale; positivity

theorem chartScale_sq (z : ℂ) : chartScale z ^ 2 = 1 + ‖z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

def chartPoint (p : Point) (z : ℂ) : Point :=
  stereoInvFun (norm_eq_of_mem_sphere p) ((2 : ℝ) • tangentPlane p z)

private theorem tangent_dist (p : Point) (z : ℂ) :
    dist (tangentPlane p z : Space) p.val = chartScale z := by
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (tangentPlane p z).property
  rw [dist_eq_norm, chartScale, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq_real,
    ho, norm_eq_of_mem_sphere p, ← Submodule.coe_norm, LinearIsometryEquiv.norm_map]
  ring_nf

theorem chartPoint_eq_inversion (p : Point) (z : ℂ) :
    (chartPoint p z : Space) = inversion (p : Space) (Real.sqrt 2) (tangentPlane p z : Space) := by
  rw [chartPoint, stereoInvFun_apply, inversion, tangent_dist]
  simp only [Submodule.coe_smul, norm_smul, Real.norm_ofNat,
    LinearIsometryEquiv.norm_map, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    chartScale_sq, vsub_eq_sub, vadd_eq_add]
  have hn : 0 < 1 + ‖z‖ ^ 2 := by positivity
  match_scalars <;> field_simp <;> ring

theorem chartPoint_dist (p : Point) (z w : ℂ) :
    dist (chartPoint p z) (chartPoint p w) =
      2 / (chartScale z * chartScale w) * ‖z - w‖ := by
  change dist (chartPoint p z : Space) (chartPoint p w : Space) = _
  rw [chartPoint_eq_inversion, chartPoint_eq_inversion, dist_inversion_inversion,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), tangent_dist, tangent_dist]
  · congr 1
    change dist (tangentPlane p z) (tangentPlane p w) = _
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
  all_goals exact dist_pos.mp (tangent_dist .. ▸ chartScale_pos _)

theorem chartPoint_dist_pole (p : Point) (z : ℂ) :
    dist (chartPoint p z) p = 2 / chartScale z := by
  change dist (chartPoint p z : Space) p.val = _
  rw [chartPoint_eq_inversion, dist_inversion_center, tangent_dist, Real.sq_sqrt (by norm_num)]

theorem chartPoint_zero (p : Point) : chartPoint p 0 = -p := by
  apply Subtype.ext
  simp [chartPoint, stereoInvFun_apply]

theorem exists_chartPoint (p y : Point) (h : y ≠ p) : ∃ z, chartPoint p z = y := by
  let w := stereographic (norm_eq_of_mem_sphere p) y
  refine ⟨(tangentPlane p).symm ((2 : ℝ)⁻¹ • w), ?_⟩
  have hy : y ∈ (stereographic (norm_eq_of_mem_sphere p)).source := by
    simpa only [stereographic_source, Set.mem_compl_iff, Set.mem_singleton_iff] using h
  unfold chartPoint
  rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
  exact (stereographic (norm_eq_of_mem_sphere p)).left_inv hy

theorem chartPoint_injective (p : Point) : Function.Injective (chartPoint p) := by
  intro z w h
  have hd := chartPoint_dist p z w
  rw [h, dist_self] at hd
  have hp := div_pos (by norm_num : (0:ℝ) < 2) (mul_pos (chartScale_pos z) (chartScale_pos w))
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hp.ne'))

end SphericalLogEnergy
