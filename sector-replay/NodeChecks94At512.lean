/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots94
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection94valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (581+t.val) = true := by decide +kernel
theorem projection94valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (597+t.val) = true := by decide +kernel
theorem projection94valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (613+t.val) = true := by decide +kernel
theorem projection94valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (629+t.val) = true := by decide +kernel
theorem projection94valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (645+t.val) = true := by decide +kernel
theorem projection94valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (661+t.val) = true := by decide +kernel
theorem projection94valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (677+t.val) = true := by decide +kernel
theorem projection94valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (693+t.val) = true := by decide +kernel
end Smale7.C07
