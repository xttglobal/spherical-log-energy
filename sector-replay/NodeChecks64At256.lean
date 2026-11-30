/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots64
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection64valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (325+t.val) = true := by decide +kernel
theorem projection64valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (341+t.val) = true := by decide +kernel
theorem projection64valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (357+t.val) = true := by decide +kernel
theorem projection64valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (373+t.val) = true := by decide +kernel
theorem projection64valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (389+t.val) = true := by decide +kernel
theorem projection64valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (405+t.val) = true := by decide +kernel
theorem projection64valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (421+t.val) = true := by decide +kernel
theorem projection64valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (437+t.val) = true := by decide +kernel
end Smale7.C07
