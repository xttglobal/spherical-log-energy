/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (325+t.val) = true := by decide +kernel
theorem projection12valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (341+t.val) = true := by decide +kernel
theorem projection12valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (357+t.val) = true := by decide +kernel
theorem projection12valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (373+t.val) = true := by decide +kernel
theorem projection12valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (389+t.val) = true := by decide +kernel
theorem projection12valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (405+t.val) = true := by decide +kernel
theorem projection12valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (421+t.val) = true := by decide +kernel
theorem projection12valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (437+t.val) = true := by decide +kernel
end Smale7.C07
