/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots75
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection75valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (325+t.val) = true := by decide +kernel
theorem projection75valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (341+t.val) = true := by decide +kernel
theorem projection75valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (357+t.val) = true := by decide +kernel
theorem projection75valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (373+t.val) = true := by decide +kernel
theorem projection75valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (389+t.val) = true := by decide +kernel
theorem projection75valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (405+t.val) = true := by decide +kernel
theorem projection75valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (421+t.val) = true := by decide +kernel
theorem projection75valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (437+t.val) = true := by decide +kernel
end Smale7.C07
