/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots87
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection87valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (581+t.val) = true := by decide +kernel
theorem projection87valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (597+t.val) = true := by decide +kernel
theorem projection87valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (613+t.val) = true := by decide +kernel
theorem projection87valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (629+t.val) = true := by decide +kernel
theorem projection87valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (645+t.val) = true := by decide +kernel
theorem projection87valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (661+t.val) = true := by decide +kernel
theorem projection87valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (677+t.val) = true := by decide +kernel
theorem projection87valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (693+t.val) = true := by decide +kernel
end Smale7.C07
