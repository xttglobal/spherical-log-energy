/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots68
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection68valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (581+t.val) = true := by decide +kernel
theorem projection68valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (597+t.val) = true := by decide +kernel
theorem projection68valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (613+t.val) = true := by decide +kernel
theorem projection68valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (629+t.val) = true := by decide +kernel
theorem projection68valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (645+t.val) = true := by decide +kernel
theorem projection68valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (661+t.val) = true := by decide +kernel
theorem projection68valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (677+t.val) = true := by decide +kernel
theorem projection68valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (693+t.val) = true := by decide +kernel
end Smale7.C07
