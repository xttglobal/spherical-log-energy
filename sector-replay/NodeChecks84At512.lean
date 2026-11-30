/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (581+t.val) = true := by decide +kernel
theorem projection84valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (597+t.val) = true := by decide +kernel
theorem projection84valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (613+t.val) = true := by decide +kernel
theorem projection84valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (629+t.val) = true := by decide +kernel
theorem projection84valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (645+t.val) = true := by decide +kernel
theorem projection84valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (661+t.val) = true := by decide +kernel
theorem projection84valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (677+t.val) = true := by decide +kernel
theorem projection84valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (693+t.val) = true := by decide +kernel
end Smale7.C07
