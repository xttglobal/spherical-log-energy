/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (325+t.val) = true := by decide +kernel
theorem projection15valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (341+t.val) = true := by decide +kernel
theorem projection15valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (357+t.val) = true := by decide +kernel
theorem projection15valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (373+t.val) = true := by decide +kernel
theorem projection15valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (389+t.val) = true := by decide +kernel
theorem projection15valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (405+t.val) = true := by decide +kernel
theorem projection15valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (421+t.val) = true := by decide +kernel
theorem projection15valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (437+t.val) = true := by decide +kernel
end Smale7.C07
