/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots0
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection0valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (325+t.val) = true := by decide +kernel
theorem projection0valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (341+t.val) = true := by decide +kernel
theorem projection0valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (357+t.val) = true := by decide +kernel
theorem projection0valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (373+t.val) = true := by decide +kernel
theorem projection0valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (389+t.val) = true := by decide +kernel
theorem projection0valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (405+t.val) = true := by decide +kernel
theorem projection0valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (421+t.val) = true := by decide +kernel
theorem projection0valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (437+t.val) = true := by decide +kernel
end Smale7.C07
