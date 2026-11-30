/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LocalSectorCurvatureSmooth
import LocalHessian
import PhysicalJets

noncomputable section
namespace SectorJet
open Smale7 Smale7.C07 SphericalLogEnergy.Sector Set Filter Topology

def sectorMatrix (A : Smale7.Symmetric3 ℝ) : SphericalLogEnergy.Sector.Symmetric3 ℝ :=
  ⟨A.xx,A.yy,A.zz,A.xy,A.xz,A.yz⟩

private theorem affine_deriv (a v : Parameters3) (t : ℝ) :
    HasDerivAt (fun t : ℝ => a+t • v) v t := by
  simpa only [zero_add,one_smul] using
    (hasDerivAt_const t a).fun_add ((hasDerivAt_id' t).smul_const v)

private theorem affine_second (F : Parameters3 → ℝ) (a v : Parameters3) (t : ℝ)
    (h : ContDiffAt ℝ 2 F (a+t • v)) :
    deriv (deriv (fun r : ℝ => F (a+r • v))) t = fderiv ℝ (fderiv ℝ F) (a+t • v) v v := by
  have line := affine_deriv a v t
  have eq : deriv (fun r : ℝ => F (a+r • v)) =ᶠ[𝓝 t] fun r => fderiv ℝ F (a+r • v) v := by
    filter_upwards [line.continuousAt.preimage_mem_nhds (h.eventually (by norm_num))] with r hr
    change ContDiffAt ℝ 2 F (a+r • v) at hr
    have df : DifferentiableAt ℝ F (a+r • v) := hr.differentiableAt (by norm_num)
    exact (df.hasFDerivAt.comp_hasDerivAt r (affine_deriv a v r)).deriv
  have df := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  let applyV := ContinuousLinearMap.apply ℝ ℝ v
  have d := applyV.hasFDerivAt.comp_hasDerivAt t (df.hasFDerivAt.comp_hasDerivAt t line)
  rw [eq.deriv_eq]; exact d.deriv

private theorem basis_decomposition (v : Parameters3) :
    v=v 0 • basis3 0+v 1 • basis3 1+v 2 • basis3 2 := by
  ext i; fin_cases i <;> simp [basis3,Pi.single_apply]

private theorem matrix_evaluation (p v : Parameters3) (h : ContDiffAt ℝ 2 finiteValue p) :
    fderiv ℝ (fderiv ℝ finiteValue) p v v = (sectorMatrix (finiteHessian p)).eval (v 0) (v 1) (v 2) := by
  let B := fderiv ℝ (fderiv ℝ finiteValue) p
  have sym : ∀ i j : Fin 3,B (basis3 i) (basis3 j)=B (basis3 j) (basis3 i) :=
    fun i j => h.isSymmSndFDerivAt (by norm_num [minSmoothness]) _ _
  change B v v = _
  conv_lhs => rw [show B v v=B (v 0 • basis3 0+v 1 • basis3 1+v 2 • basis3 2)
    (v 0 • basis3 0+v 1 • basis3 1+v 2 • basis3 2) from congrArg₂ (fun x y => B x y) (basis_decomposition v) (basis_decomposition v)]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _ = B (basis3 0) (basis3 0)*(v 0)^2+B (basis3 1) (basis3 1)*(v 1)^2+
    B (basis3 2) (basis3 2)*(v 2)^2+2*B (basis3 1) (basis3 0)*v 0*v 1+
    2*B (basis3 2) (basis3 0)*v 0*v 2+2*B (basis3 2) (basis3 1)*v 1*v 2
  rw [sym 0 1,sym 0 2,sym 1 2]; ring

/-- The ordered Fréchet entries of the certified finite physical action give the
ordinary second derivative of its restriction to every affine parameter line. -/
theorem finite_directional_second (a v : Parameters3) (t : ℝ)
    (hb : localBox.Contains ((a+t • v) 0) ((a+t • v) 1) ((a+t • v) 2)) :
    deriv (deriv (fun r : ℝ => finiteValue (a+r • v))) t =
      (sectorMatrix (finiteHessian (a+t • v))).eval (v 0) (v 1) (v 2) := by
  have h : ContDiffAt ℝ 2 finiteValue (a+t • v) := local_finiteAction_contDiff hb
  exact (affine_second _ _ _ _ h).trans (matrix_evaluation _ _ h)

end SectorJet
