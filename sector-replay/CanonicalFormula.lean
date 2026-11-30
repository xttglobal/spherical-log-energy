/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations1152
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

/-- Kernel conversion compares the canonical register formulas in the free arithmetic signature.
No real transcendental or interval expression is normalized in this step. -/
theorem weighted_expansion {α : Type} (A : NodeArithmetic α) (v : ℕ → α) :
    term1257 A v = A.weighted v := by rfl

theorem weightedNode_eq (v : ℕ → ℝ) :
    let V := Smale7.runReal weightedNode.code 69 v
    V 1257 = realArithmetic.weighted V :=
  (term1257_correct _ (nodeEquations_run v)).symm.trans (weighted_expansion _ _)
end Smale7.C07
