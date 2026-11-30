/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots38
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection38valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (325+t.val) = true := by decide +kernel
theorem projection38valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (341+t.val) = true := by decide +kernel
theorem projection38valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (357+t.val) = true := by decide +kernel
theorem projection38valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (373+t.val) = true := by decide +kernel
theorem projection38valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (389+t.val) = true := by decide +kernel
theorem projection38valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (405+t.val) = true := by decide +kernel
theorem projection38valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (421+t.val) = true := by decide +kernel
theorem projection38valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (437+t.val) = true := by decide +kernel
end Smale7.C07
