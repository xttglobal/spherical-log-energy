/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots17
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection17valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (325+t.val) = true := by decide +kernel
theorem projection17valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (341+t.val) = true := by decide +kernel
theorem projection17valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (357+t.val) = true := by decide +kernel
theorem projection17valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (373+t.val) = true := by decide +kernel
theorem projection17valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (389+t.val) = true := by decide +kernel
theorem projection17valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (405+t.val) = true := by decide +kernel
theorem projection17valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (421+t.val) = true := by decide +kernel
theorem projection17valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (437+t.val) = true := by decide +kernel
end Smale7.C07
