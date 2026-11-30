/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots17
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection17valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (581+t.val) = true := by decide +kernel
theorem projection17valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (597+t.val) = true := by decide +kernel
theorem projection17valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (613+t.val) = true := by decide +kernel
theorem projection17valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (629+t.val) = true := by decide +kernel
theorem projection17valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (645+t.val) = true := by decide +kernel
theorem projection17valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (661+t.val) = true := by decide +kernel
theorem projection17valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (677+t.val) = true := by decide +kernel
theorem projection17valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (693+t.val) = true := by decide +kernel
end Smale7.C07
