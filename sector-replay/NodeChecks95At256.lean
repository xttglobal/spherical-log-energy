/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots95
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection95valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (325+t.val) = true := by decide +kernel
theorem projection95valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (341+t.val) = true := by decide +kernel
theorem projection95valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (357+t.val) = true := by decide +kernel
theorem projection95valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (373+t.val) = true := by decide +kernel
theorem projection95valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (389+t.val) = true := by decide +kernel
theorem projection95valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (405+t.val) = true := by decide +kernel
theorem projection95valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (421+t.val) = true := by decide +kernel
theorem projection95valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (437+t.val) = true := by decide +kernel
end Smale7.C07
