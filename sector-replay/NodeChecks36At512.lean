/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots36
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection36valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (581+t.val) = true := by decide +kernel
theorem projection36valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (597+t.val) = true := by decide +kernel
theorem projection36valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (613+t.val) = true := by decide +kernel
theorem projection36valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (629+t.val) = true := by decide +kernel
theorem projection36valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (645+t.val) = true := by decide +kernel
theorem projection36valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (661+t.val) = true := by decide +kernel
theorem projection36valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (677+t.val) = true := by decide +kernel
theorem projection36valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (693+t.val) = true := by decide +kernel
end Smale7.C07
