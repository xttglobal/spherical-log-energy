/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots36
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection36valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (325+t.val) = true := by decide +kernel
theorem projection36valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (341+t.val) = true := by decide +kernel
theorem projection36valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (357+t.val) = true := by decide +kernel
theorem projection36valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (373+t.val) = true := by decide +kernel
theorem projection36valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (389+t.val) = true := by decide +kernel
theorem projection36valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (405+t.val) = true := by decide +kernel
theorem projection36valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (421+t.val) = true := by decide +kernel
theorem projection36valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (437+t.val) = true := by decide +kernel
end Smale7.C07
