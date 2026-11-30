/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (581+t.val) = true := by decide +kernel
theorem projection12valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (597+t.val) = true := by decide +kernel
theorem projection12valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (613+t.val) = true := by decide +kernel
theorem projection12valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (629+t.val) = true := by decide +kernel
theorem projection12valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (645+t.val) = true := by decide +kernel
theorem projection12valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (661+t.val) = true := by decide +kernel
theorem projection12valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (677+t.val) = true := by decide +kernel
theorem projection12valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (693+t.val) = true := by decide +kernel
end Smale7.C07
