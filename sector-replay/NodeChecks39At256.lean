/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots39
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection39valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (325+t.val) = true := by decide +kernel
theorem projection39valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (341+t.val) = true := by decide +kernel
theorem projection39valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (357+t.val) = true := by decide +kernel
theorem projection39valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (373+t.val) = true := by decide +kernel
theorem projection39valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (389+t.val) = true := by decide +kernel
theorem projection39valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (405+t.val) = true := by decide +kernel
theorem projection39valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (421+t.val) = true := by decide +kernel
theorem projection39valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (437+t.val) = true := by decide +kernel
end Smale7.C07
