/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (325+t.val) = true := by decide +kernel
theorem projection1valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (341+t.val) = true := by decide +kernel
theorem projection1valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (357+t.val) = true := by decide +kernel
theorem projection1valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (373+t.val) = true := by decide +kernel
theorem projection1valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (389+t.val) = true := by decide +kernel
theorem projection1valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (405+t.val) = true := by decide +kernel
theorem projection1valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (421+t.val) = true := by decide +kernel
theorem projection1valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (437+t.val) = true := by decide +kernel
end Smale7.C07
