/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots0
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection0valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (581+t.val) = true := by decide +kernel
theorem projection0valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (597+t.val) = true := by decide +kernel
theorem projection0valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (613+t.val) = true := by decide +kernel
theorem projection0valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (629+t.val) = true := by decide +kernel
theorem projection0valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (645+t.val) = true := by decide +kernel
theorem projection0valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (661+t.val) = true := by decide +kernel
theorem projection0valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (677+t.val) = true := by decide +kernel
theorem projection0valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap0 (693+t.val) = true := by decide +kernel
end Smale7.C07
