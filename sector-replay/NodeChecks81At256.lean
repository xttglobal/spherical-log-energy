/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots81
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection81valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (325+t.val) = true := by decide +kernel
theorem projection81valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (341+t.val) = true := by decide +kernel
theorem projection81valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (357+t.val) = true := by decide +kernel
theorem projection81valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (373+t.val) = true := by decide +kernel
theorem projection81valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (389+t.val) = true := by decide +kernel
theorem projection81valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (405+t.val) = true := by decide +kernel
theorem projection81valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (421+t.val) = true := by decide +kernel
theorem projection81valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (437+t.val) = true := by decide +kernel
end Smale7.C07
