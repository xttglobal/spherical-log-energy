/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (581+t.val) = true := by decide +kernel
theorem projection50valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (597+t.val) = true := by decide +kernel
theorem projection50valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (613+t.val) = true := by decide +kernel
theorem projection50valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (629+t.val) = true := by decide +kernel
theorem projection50valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (645+t.val) = true := by decide +kernel
theorem projection50valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (661+t.val) = true := by decide +kernel
theorem projection50valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (677+t.val) = true := by decide +kernel
theorem projection50valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (693+t.val) = true := by decide +kernel
end Smale7.C07
