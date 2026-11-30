/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (581+t.val) = true := by decide +kernel
theorem projection42valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (597+t.val) = true := by decide +kernel
theorem projection42valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (613+t.val) = true := by decide +kernel
theorem projection42valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (629+t.val) = true := by decide +kernel
theorem projection42valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (645+t.val) = true := by decide +kernel
theorem projection42valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (661+t.val) = true := by decide +kernel
theorem projection42valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (677+t.val) = true := by decide +kernel
theorem projection42valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (693+t.val) = true := by decide +kernel
end Smale7.C07
