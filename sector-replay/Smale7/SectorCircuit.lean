/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.Generated.SectorProgram
import Smale7.DerivativeTaylor

/-! The checked circuit transformation is instantiated at the complete c07
finite function. Numerical derivative bounds and the analytic bridge remain
separate obligations; neither is assumed as a theorem here. -/

namespace Smale7.C07

open LeanCert.Core LeanCert.Engine

def sectorExpressionProgram : ExpressionProgram := sectorProgram.map Instruction.toExpression

set_option maxHeartbeats 0 in
theorem sectorWellFormed : wellFormed sectorExpressionProgram sectorInputCount = true := by
  exact wholeSector.valid

theorem sectorDualWellFormed :
    wellFormed (dualProgram sectorExpressionProgram) (2 * sectorInputCount) = true :=
  wellFormed_dualProgram _ _ sectorWellFormed

theorem sectorDoubleDualWellFormed :
    wellFormed (dualProgram (dualProgram sectorExpressionProgram))
      (2 * (2 * sectorInputCount)) = true :=
  wellFormed_dualProgram _ _ sectorDualWellFormed

theorem sectorDerivative_mem_of_check (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (input output : Array IntervalDyadic) (env : ℝ → Nat → ℝ)
    (derivatives : Nat → ℝ) (t : ℝ)
    (hinputs : ∀ i, HasDerivAt (fun s => env s i) (derivatives i) t)
    (hsize : input.size = 2 * sectorInputCount)
    (hmem : envMemDyadic (interleave (env t) derivatives) (arrayEnv input))
    (hcheck : runExpressionArray cfg (dualProgram sectorExpressionProgram) input = some output) :
    deriv (fun s => runReal sectorProgram sectorInputCount (env s) sectorOutput) t ∈
      arrayEnv output (2 * sectorOutput + 1) := by
  have h := derivative_mem_of_check cfg hprec sectorExpressionProgram sectorInputCount
    input output env derivatives t hinputs hsize hmem sectorWellFormed hcheck sectorOutput
  simpa only [sectorExpressionProgram, runExpressions_of_instructions] using h

#print axioms sectorWellFormed
#print axioms sectorDerivative_mem_of_check

theorem sectorHigherDerivative_mem_of_check (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (ds : List (Nat → ℝ)) (input output : Array IntervalDyadic) (v : Nat → ℝ)
    (hsize : input.size = repeatedInputCount ds.length sectorInputCount)
    (hmem : envMemDyadic (jetInput ds v) (arrayEnv input))
    (hcheck : runExpressionArray cfg (repeatedDual ds.length sectorExpressionProgram)
      input = some output) :
    higherDerivative ds (fun w => runReal sectorProgram sectorInputCount w sectorOutput) v ∈
      arrayEnv output (repeatedOutputIndex ds.length sectorOutput) := by
  have h := higherDerivative_mem_of_check cfg hprec ds sectorExpressionProgram sectorInputCount
    input output v hsize hmem sectorWellFormed hcheck sectorOutput
  simpa only [sectorExpressionProgram, runExpressions_of_instructions] using h

#print axioms sectorHigherDerivative_mem_of_check

theorem sectorCheckedQuadraticLower (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (input output : Array IntervalDyadic) (v d : Nat → ℝ) (lower : ℚ)
    (hsize : input.size = repeatedInputCount 2 sectorInputCount)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      envMemDyadic (jetInput [d, d] (affineEnv v d t)) (arrayEnv input))
    (hcheck : runExpressionArray cfg (repeatedDual 2 sectorExpressionProgram) input = some output)
    (hlower : lower ≤ (arrayEnv output (repeatedOutputIndex 2 sectorOutput)).lo.toRat) :
    runReal sectorProgram sectorInputCount v sectorOutput +
        directionalDerivative d (fun w => runReal sectorProgram sectorInputCount w sectorOutput) v +
        (lower : ℝ) / 2 ≤
      runReal sectorProgram sectorInputCount (affineEnv v d 1) sectorOutput := by
  have h := checked_program_quadraticLower cfg hprec sectorExpressionProgram sectorInputCount
    input output v d sectorOutput lower sectorWellFormed hsize hmem hcheck hlower
  simpa only [sectorExpressionProgram, runExpressions_of_instructions] using h

#print axioms sectorCheckedQuadraticLower

end Smale7.C07
