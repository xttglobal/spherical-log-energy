/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots5
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection5valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (581+t.val) = true := by decide +kernel
theorem projection5valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (597+t.val) = true := by decide +kernel
theorem projection5valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (613+t.val) = true := by decide +kernel
theorem projection5valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (629+t.val) = true := by decide +kernel
theorem projection5valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (645+t.val) = true := by decide +kernel
theorem projection5valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (661+t.val) = true := by decide +kernel
theorem projection5valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (677+t.val) = true := by decide +kernel
theorem projection5valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (693+t.val) = true := by decide +kernel
end Smale7.C07
