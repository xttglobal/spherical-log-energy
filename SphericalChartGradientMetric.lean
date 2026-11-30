/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalLipschitzGradient
import SphericalGeodesicTrial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Set Real Metric Filter MeasureTheory Submodule
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

def sphereEmbedding (p : Point) (z : ℂ) : Space := chartPoint p z
def chartFactor (z : ℂ) := 2/(1+‖z‖^2)
def chartDifferential (p : Point) (z : ℂ) := fderiv ℝ (sphereEmbedding p) z

theorem sphereEmbedding_smooth (p : Point) : ContDiff ℝ ⊤ (sphereEmbedding p) := by
  have he : sphereEmbedding p = fun z => (2/(1+‖z‖^2)) • (tangentPlane p z : Space) +
      ((‖z‖^2-1)/(1+‖z‖^2)) • (p:Space) := by
    funext z
    rw [sphereEmbedding,chartPoint,stereoInvFun_apply]
    simp only [Submodule.coe_smul,norm_smul,Real.norm_ofNat,LinearIsometryEquiv.norm_map]
    have h : 0 < 1+‖z‖^2 := by positivity
    match_scalars <;> field_simp <;> ring
  rw [he]
  have hq : ContDiff ℝ ⊤ (fun z : ℂ => 1+‖z‖^2) := contDiff_const.add (contDiff_norm_sq ℝ)
  have hn (z : ℂ) : 1+‖z‖^2 ≠ 0 := by positivity
  have hv : ContDiff ℝ ⊤ (fun z => (tangentPlane p z : Space)) :=
    (ℝ ∙ (p:Space))ᗮ.subtypeL.contDiff.comp (tangentPlane p).toContinuousLinearEquiv.contDiff
  exact ((contDiff_const.div hq hn).smul hv).add ((((contDiff_norm_sq ℝ).sub contDiff_const).div hq hn).smul contDiff_const)

theorem chartLine_hasDerivAt (p : Point) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => sphereEmbedding p (z+t • v)) (chartDifferential p z v) 0 := by
  have h : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have e := ((sphereEmbedding_smooth p).differentiable (by norm_num) z).hasFDerivAt
  simpa [Function.comp_def,chartDifferential] using (show HasFDerivAt (sphereEmbedding p) (chartDifferential p z) (z+(0:ℝ) • v) by simpa [chartDifferential] using e).comp_hasDerivAt 0 h

/-- The genuine differential of the chart is conformal with the precise
factor used in the spherical area and Dirichlet integrals. -/
theorem chartDifferential_norm (p : Point) (z v : ℂ) : ‖chartDifferential p z v‖ = chartFactor z*‖v‖ := by
  let g (t : ℝ) := sphereEmbedding p (z+t • v)
  have hh := ((chartLine_hasDerivAt p z v).tendsto_slope.norm)
  have hc : Continuous (fun t : ℝ => 2/(chartScale (z+t • v)*chartScale z)*‖v‖) := by
    apply Continuous.mul _ continuous_const
    apply continuous_const.div
    · unfold chartScale; fun_prop
    · exact fun t => mul_ne_zero (chartScale_pos _).ne' (chartScale_pos _).ne'
  have hs : Tendsto (fun t : ℝ => ‖slope g 0 t‖) (𝓝[≠] 0) (𝓝 (chartFactor z*‖v‖)) := by
    have hl := hc.continuousAt (x := 0) |>.continuousWithinAt (s := ({0}:Set ℝ)ᶜ) |>.tendsto
    apply (show Tendsto _ (𝓝[≠] (0:ℝ)) (𝓝 (chartFactor z*‖v‖)) from by simpa [chartFactor,←sq,chartScale_sq] using hl).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [slope_def_module,norm_smul,←dist_eq_norm]
    change _ = ‖(t-0)⁻¹‖ * dist (chartPoint p (z+t • v)) (chartPoint p (z+(0:ℝ) • v))
    rw [zero_smul,add_zero,chartPoint_dist,add_sub_cancel_left,norm_smul,sub_zero,norm_inv]
    field_simp [norm_ne_zero_iff.mpr ht']
    <;> simp [Complex.real_smul,mul_comm]
  exact tendsto_nhds_unique hh hs

theorem chartDifferential_inner (p : Point) (z v w : ℂ) :
    ⟪chartDifferential p z v,chartDifferential p z w⟫_ℝ = chartFactor z^2*⟪v,w⟫_ℝ := by
  have h := congrArg (fun a : ℝ => a^2) (chartDifferential_norm p z (v+w))
  simp only [map_add,norm_add_sq_real,mul_pow,chartDifferential_norm] at h
  nlinarith

theorem chartDifferential_tangent (p : Point) (z v : ℂ) :
    ⟪chartDifferential p z v,sphereEmbedding p z⟫_ℝ = 0 := by
  have h := (chartLine_hasDerivAt p z v).norm_sq
  have hn (t : ℝ) : ‖sphereEmbedding p (z+t • v)‖^2=1 := by simp [sphereEmbedding,norm_eq_of_mem_sphere]
  simp_rw [hn] at h
  have h₀ := h.unique (hasDerivAt_const (0:ℝ) 1)
  simp only [zero_smul,add_zero] at h₀
  rw [real_inner_comm]
  linarith

theorem tangent_frame_identity (y : Point) {v w G : Space} {c : ℝ} (hc : 0<c) (hv : ‖v‖=c) (hw : ‖w‖=c)
    (hvw : ⟪v,w⟫_ℝ=0) (hvy : ⟪v,(y:Space)⟫_ℝ=0) (hwy : ⟪w,(y:Space)⟫_ℝ=0) (hG : ⟪G,(y:Space)⟫_ℝ=0) :
    ⟪v,G⟫_ℝ^2+⟪w,G⟫_ℝ^2 = c^2*‖G‖^2 := by
  let b : Fin 3 → Space := ![c⁻¹ • v,c⁻¹ • w,(y:Space)]
  have hon : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [b,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hv,hw,hvw,hvy,hwy,real_inner_comm w v,real_inner_comm (y:Space) v,real_inner_comm (y:Space) w,norm_eq_of_mem_sphere,hc.ne']
    all_goals first
      | exact (real_inner_comm v w).trans hvw
      | exact (real_inner_comm v (y:Space)).trans hvy
      | exact (real_inner_comm w (y:Space)).trans hwy
      | solve | simp [norm_smul,hv,hw,Real.norm_eq_abs,abs_of_pos hc,hc.ne']
      | left; simp [norm_smul,hv,hw,Real.norm_eq_abs,abs_of_pos hc,hc.ne']
  have hspan := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space,finrank_euclideanSpace_fin])
  let B := OrthonormalBasis.mk hon hspan.ge
  have e := B.sum_sq_norm_inner_left G
  simp only [B,OrthonormalBasis.coe_mk,Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,b,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm G v,real_inner_comm G w,hG,Real.norm_eq_abs,sq_abs] at e
  have hl : (![↑y] : Fin 1 → Space) default=(y:Space) := rfl
  rw [hl,hG] at e
  field_simp [hc.ne'] at e
  rw [real_inner_comm G v,real_inner_comm G w]
  nlinarith

end SphericalLogEnergy
