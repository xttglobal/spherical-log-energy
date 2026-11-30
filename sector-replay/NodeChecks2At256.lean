/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (325+t.val) = true := by decide +kernel
theorem projection2valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (341+t.val) = true := by decide +kernel
theorem projection2valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (357+t.val) = true := by decide +kernel
theorem projection2valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (373+t.val) = true := by decide +kernel
theorem projection2valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (389+t.val) = true := by decide +kernel
theorem projection2valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (405+t.val) = true := by decide +kernel
theorem projection2valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (421+t.val) = true := by decide +kernel
theorem projection2valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (437+t.val) = true := by decide +kernel
end Smale7.C07
