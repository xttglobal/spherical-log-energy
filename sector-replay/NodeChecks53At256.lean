/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots53
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection53valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (325+t.val) = true := by decide +kernel
theorem projection53valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (341+t.val) = true := by decide +kernel
theorem projection53valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (357+t.val) = true := by decide +kernel
theorem projection53valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (373+t.val) = true := by decide +kernel
theorem projection53valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (389+t.val) = true := by decide +kernel
theorem projection53valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (405+t.val) = true := by decide +kernel
theorem projection53valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (421+t.val) = true := by decide +kernel
theorem projection53valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (437+t.val) = true := by decide +kernel
end Smale7.C07
