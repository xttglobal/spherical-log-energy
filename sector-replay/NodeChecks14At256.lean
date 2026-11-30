/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots14
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection14valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (325+t.val) = true := by decide +kernel
theorem projection14valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (341+t.val) = true := by decide +kernel
theorem projection14valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (357+t.val) = true := by decide +kernel
theorem projection14valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (373+t.val) = true := by decide +kernel
theorem projection14valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (389+t.val) = true := by decide +kernel
theorem projection14valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (405+t.val) = true := by decide +kernel
theorem projection14valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (421+t.val) = true := by decide +kernel
theorem projection14valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (437+t.val) = true := by decide +kernel
end Smale7.C07
