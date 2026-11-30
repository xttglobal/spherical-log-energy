/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WeightedNode
import NodeRealOps
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def checkedNodeGate (i : Nat) (s : Instruction) : Bool :=
  decide (69 ≤ i ∧ i < 1258 ∧ (weightedLookup.read i).toExpression = s.toExpression)

def NodeEquations (V : Nat → ℝ) : Prop :=
  ∀ (i : Nat) (s : Instruction),checkedNodeGate i s = true → V i = s.toExpression.eval V

theorem nodeEquations_run (v : Nat → ℝ) : NodeEquations (runReal weightedNode.code 69 v) := by
  intro i s h
  obtain ⟨ha,hb,he⟩ := of_decide_eq_true h
  exact (runReal_gate _ 69 v weightedNode.valid ha (weightedNode.next_eq.symm ▸ hb)).trans
    (congrArg (fun e : Smale7.Expression => e.eval (runReal weightedNode.code 69 v))
      ((congrArg Instruction.toExpression (weightedLookup.correct i ha hb)).trans he))
end Smale7.C07
