/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (581+t.val) = true := by decide +kernel
theorem projection1valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (597+t.val) = true := by decide +kernel
theorem projection1valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (613+t.val) = true := by decide +kernel
theorem projection1valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (629+t.val) = true := by decide +kernel
theorem projection1valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (645+t.val) = true := by decide +kernel
theorem projection1valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (661+t.val) = true := by decide +kernel
theorem projection1valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (677+t.val) = true := by decide +kernel
theorem projection1valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (693+t.val) = true := by decide +kernel
end Smale7.C07
