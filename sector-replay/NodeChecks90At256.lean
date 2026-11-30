/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots90
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection90valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (325+t.val) = true := by decide +kernel
theorem projection90valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (341+t.val) = true := by decide +kernel
theorem projection90valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (357+t.val) = true := by decide +kernel
theorem projection90valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (373+t.val) = true := by decide +kernel
theorem projection90valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (389+t.val) = true := by decide +kernel
theorem projection90valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (405+t.val) = true := by decide +kernel
theorem projection90valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (421+t.val) = true := by decide +kernel
theorem projection90valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (437+t.val) = true := by decide +kernel
end Smale7.C07
