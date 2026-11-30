/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots53
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection53valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (581+t.val) = true := by decide +kernel
theorem projection53valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (597+t.val) = true := by decide +kernel
theorem projection53valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (613+t.val) = true := by decide +kernel
theorem projection53valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (629+t.val) = true := by decide +kernel
theorem projection53valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (645+t.val) = true := by decide +kernel
theorem projection53valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (661+t.val) = true := by decide +kernel
theorem projection53valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (677+t.val) = true := by decide +kernel
theorem projection53valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap53 (693+t.val) = true := by decide +kernel
end Smale7.C07
