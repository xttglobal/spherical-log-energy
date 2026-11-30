/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (581+t.val) = true := by decide +kernel
theorem projection15valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (597+t.val) = true := by decide +kernel
theorem projection15valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (613+t.val) = true := by decide +kernel
theorem projection15valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (629+t.val) = true := by decide +kernel
theorem projection15valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (645+t.val) = true := by decide +kernel
theorem projection15valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (661+t.val) = true := by decide +kernel
theorem projection15valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (677+t.val) = true := by decide +kernel
theorem projection15valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (693+t.val) = true := by decide +kernel
end Smale7.C07
