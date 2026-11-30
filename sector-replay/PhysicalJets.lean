/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LocalJet
import SectorPhysicalEvaluation

noncomputable section
namespace SectorJet
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SphericalLogEnergy.Sector

def finiteValue (x : Parameters3) := latticeModel.finiteAction (x 0) (x 1) (x 2)

private def physicalEnv := sectorEnv (archivedValue physicalCalibrationEnclosures)

private theorem env_at (x : Parameters3) : parameterEnv (physicalEnv 0) x = physicalEnv x := by
  simpa only [zero_add,physicalEnv] using
    (sectorEnv_parameter (archivedValue physicalCalibrationEnclosures) 0 x).symm

private theorem function_eq :
    (fun x => runExpressions sectorExpressionProgram sectorInputCount
      (parameterEnv (physicalEnv 0) x) sectorOutput) = finiteValue := by
  funext x
  rw [env_at,sectorExpressionProgram,runExpressions_of_instructions]
  exact actual_finite_evaluation x

def finiteHessian (x : Parameters3) : Smale7.Symmetric3 ℝ :=
  let h (i j : Fin 3) := fderiv ℝ (fderiv ℝ finiteValue) x (basis3 j) (basis3 i)
  ⟨h 0 0,h 1 1,h 2 2,h 0 1,h 0 2,h 1 2⟩

def matrix3 {α : Type*} (A : Smale7.Symmetric3 α) : Matrix (Fin 3) (Fin 3) α :=
  ![![A.xx,A.xy,A.xz],![A.xy,A.yy,A.yz],![A.xz,A.yz,A.zz]]

theorem matrix_encloses_fderiv (x : Parameters3)
    (hd : programDomain sectorExpressionProgram sectorInputCount
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x))
    (I : Smale7.Symmetric3 IntervalDyadic) (h : (finiteHessian x).Enclosed I)
    (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ finiteValue) x (basis3 j) (basis3 i) ∈ matrix3 I i j := by
  have hdom : programDomain sectorExpressionProgram sectorInputCount (parameterEnv (physicalEnv 0) x) := by
    rwa [env_at]
  have hsmooth : ContDiffAt ℝ 2 finiteValue x := by
    rw [← function_eq]
    exact runExpressions_contDiffAt sectorExpressionProgram sectorInputCount 2 (parameterEnv (physicalEnv 0)) x
      (parameterEnv_contDiffAt (physicalEnv 0) x 2) hdom sectorOutput
  have hs := hsmooth.isSymmSndFDerivAt (by norm_num [minSmoothness])
  have eqn (u v : Fin 3) : fderiv ℝ (fderiv ℝ finiteValue) x (basis3 u) (basis3 v) =
      fderiv ℝ (fderiv ℝ finiteValue) x (basis3 v) (basis3 u) := hs _ _
  obtain ⟨xx,yy,zz,xy,xz,yz⟩ := h
  fin_cases i <;> fin_cases j
  · exact xx
  · exact xy
  · exact xz
  · exact Eq.mpr (congrArg (fun t : ℝ => t ∈ I.xy) (eqn 0 1)) xy
  · exact yy
  · exact yz
  · exact Eq.mpr (congrArg (fun t : ℝ => t ∈ I.xz) (eqn 0 2)) xz
  · exact Eq.mpr (congrArg (fun t : ℝ => t ∈ I.yz) (eqn 1 2)) yz
  · exact zz

theorem physical_hessian_eq (x : Parameters3)
    (hdom : programDomain sectorExpressionProgram sectorInputCount
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x)) :
    programHessian3 sectorExpressionProgram sectorInputCount sectorOutput
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) 0 = finiteHessian x := by
  have hd : programDomain sectorExpressionProgram sectorInputCount (parameterEnv (physicalEnv 0) x) := by
    rw [env_at]
    exact hdom
  have entry (i j : Fin 3) : higherDerivative [embed3 (basis3 i),embed3 (basis3 j)]
      (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
      (sectorEnv (archivedValue physicalCalibrationEnclosures) x) =
      fderiv ℝ (fderiv ℝ finiteValue) x (basis3 j) (basis3 i) := by
    have e := program_second_eq_fderiv sectorExpressionProgram sectorInputCount
      sectorOutput (physicalEnv 0) x (basis3 i) (basis3 j) hd
    rw [function_eq,env_at] at e
    exact e
  simp only [programHessian3,parameterEnv_zero,finiteHessian,entry]

theorem physical_local_of_jets
    (hconst : envMemDyadic (archivedValue physicalCalibrationEnclosures) (arrayEnv constantInputs))
    (x : Parameters3) (hx : localBox.Contains (x 0) (x 1) (x 2))
    (hessian : Fin 6 → Array IntervalDyadic) (third : Fin 10 → Array IntervalDyadic)
    (hH : ∀ k, sampleJet canonicalPrograms (leafInput localLeaf true) hessianPairs[k.val]! = .ok (hessian k))
    (ht : ∀ k, sampleJet canonicalPrograms (leafInput localLeaf false) thirdTriples[k.val]! = .ok (third k))
    (hp : localBoundsPass (sampledTaylorHessian localLeaf hessian third) = true) :
    LocalFiniteBounds (finiteHessian x) := by
  have hd := (sampled_third localLeaf (archivedValue physicalCalibrationEnclosures) hconst x
    (localLeaf_contains x hx) 0 (third 0) (ht 0)).1
  rw [← physical_hessian_eq x hd]
  exact localHessian_of_jets _ hconst x hx hessian third hH ht hp

theorem physical_enclosure_of_jets
    (hconst : envMemDyadic (archivedValue physicalCalibrationEnclosures) (arrayEnv constantInputs))
    (x : Parameters3) (hx : localBox.Contains (x 0) (x 1) (x 2))
    (hessian : Fin 6 → Array IntervalDyadic) (third : Fin 10 → Array IntervalDyadic)
    (hH : ∀ k, sampleJet canonicalPrograms (leafInput localLeaf true) hessianPairs[k.val]! = .ok (hessian k))
    (ht : ∀ k, sampleJet canonicalPrograms (leafInput localLeaf false) thirdTriples[k.val]! = .ok (third k)) :
    (finiteHessian x).Enclosed (sampledTaylorHessian localLeaf hessian third) := by
  have hl := localLeaf_contains x hx
  have hd := (sampled_third localLeaf (archivedValue physicalCalibrationEnclosures) hconst x
    hl 0 (third 0) (ht 0)).1
  rw [← physical_hessian_eq x hd]
  obtain ⟨hc,_,hr⟩ := leafGeometryCheck_sound localLeaf localGeometry
  exact sampledTaylorHessian_enclosed localLeaf _ hconst x hc hl hr hessian third hH ht

theorem physical_leaf_lower (leaf : NumericLeaf)
    (hconst : envMemDyadic (archivedValue physicalCalibrationEnclosures) (arrayEnv constantInputs))
    (hrow : ∀ (constants : ℕ → ℝ), envMemDyadic constants (arrayEnv constantInputs) →
      ∀ x, LeafContains leaf x → (1/10000000000:ℝ) <
        runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput)
    (x : Parameters3) (hx : LeafContains leaf x) : (1/10000000000:ℝ) < finiteValue x := by
  rw [finiteValue,← actual_finite_evaluation x]
  exact hrow _ hconst x hx

end SectorJet
