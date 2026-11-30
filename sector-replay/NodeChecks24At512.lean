/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (581+t.val) = true := by decide +kernel
theorem projection24valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (597+t.val) = true := by decide +kernel
theorem projection24valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (613+t.val) = true := by decide +kernel
theorem projection24valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (629+t.val) = true := by decide +kernel
theorem projection24valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (645+t.val) = true := by decide +kernel
theorem projection24valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (661+t.val) = true := by decide +kernel
theorem projection24valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (677+t.val) = true := by decide +kernel
theorem projection24valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (693+t.val) = true := by decide +kernel
end Smale7.C07
