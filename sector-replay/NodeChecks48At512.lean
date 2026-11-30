/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (581+t.val) = true := by decide +kernel
theorem projection48valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (597+t.val) = true := by decide +kernel
theorem projection48valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (613+t.val) = true := by decide +kernel
theorem projection48valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (629+t.val) = true := by decide +kernel
theorem projection48valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (645+t.val) = true := by decide +kernel
theorem projection48valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (661+t.val) = true := by decide +kernel
theorem projection48valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (677+t.val) = true := by decide +kernel
theorem projection48valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (693+t.val) = true := by decide +kernel
end Smale7.C07
