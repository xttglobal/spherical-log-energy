/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots68
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection68valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (325+t.val) = true := by decide +kernel
theorem projection68valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (341+t.val) = true := by decide +kernel
theorem projection68valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (357+t.val) = true := by decide +kernel
theorem projection68valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (373+t.val) = true := by decide +kernel
theorem projection68valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (389+t.val) = true := by decide +kernel
theorem projection68valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (405+t.val) = true := by decide +kernel
theorem projection68valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (421+t.val) = true := by decide +kernel
theorem projection68valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (437+t.val) = true := by decide +kernel
end Smale7.C07
