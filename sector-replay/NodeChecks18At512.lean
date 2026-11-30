/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots18
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection18valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (581+t.val) = true := by decide +kernel
theorem projection18valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (597+t.val) = true := by decide +kernel
theorem projection18valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (613+t.val) = true := by decide +kernel
theorem projection18valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (629+t.val) = true := by decide +kernel
theorem projection18valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (645+t.val) = true := by decide +kernel
theorem projection18valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (661+t.val) = true := by decide +kernel
theorem projection18valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (677+t.val) = true := by decide +kernel
theorem projection18valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (693+t.val) = true := by decide +kernel
end Smale7.C07
