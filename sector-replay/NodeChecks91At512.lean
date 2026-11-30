/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots91
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection91valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (581+t.val) = true := by decide +kernel
theorem projection91valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (597+t.val) = true := by decide +kernel
theorem projection91valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (613+t.val) = true := by decide +kernel
theorem projection91valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (629+t.val) = true := by decide +kernel
theorem projection91valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (645+t.val) = true := by decide +kernel
theorem projection91valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (661+t.val) = true := by decide +kernel
theorem projection91valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (677+t.val) = true := by decide +kernel
theorem projection91valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (693+t.val) = true := by decide +kernel
end Smale7.C07
