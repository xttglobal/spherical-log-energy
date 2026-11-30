/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots94
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection94valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (325+t.val) = true := by decide +kernel
theorem projection94valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (341+t.val) = true := by decide +kernel
theorem projection94valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (357+t.val) = true := by decide +kernel
theorem projection94valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (373+t.val) = true := by decide +kernel
theorem projection94valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (389+t.val) = true := by decide +kernel
theorem projection94valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (405+t.val) = true := by decide +kernel
theorem projection94valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (421+t.val) = true := by decide +kernel
theorem projection94valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (437+t.val) = true := by decide +kernel
end Smale7.C07
