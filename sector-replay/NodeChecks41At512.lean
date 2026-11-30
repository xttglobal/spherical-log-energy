/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots41
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection41valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (581+t.val) = true := by decide +kernel
theorem projection41valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (597+t.val) = true := by decide +kernel
theorem projection41valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (613+t.val) = true := by decide +kernel
theorem projection41valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (629+t.val) = true := by decide +kernel
theorem projection41valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (645+t.val) = true := by decide +kernel
theorem projection41valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (661+t.val) = true := by decide +kernel
theorem projection41valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (677+t.val) = true := by decide +kernel
theorem projection41valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (693+t.val) = true := by decide +kernel
end Smale7.C07
