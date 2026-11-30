/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (325+t.val) = true := by decide +kernel
theorem projection3valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (341+t.val) = true := by decide +kernel
theorem projection3valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (357+t.val) = true := by decide +kernel
theorem projection3valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (373+t.val) = true := by decide +kernel
theorem projection3valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (389+t.val) = true := by decide +kernel
theorem projection3valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (405+t.val) = true := by decide +kernel
theorem projection3valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (421+t.val) = true := by decide +kernel
theorem projection3valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (437+t.val) = true := by decide +kernel
end Smale7.C07
