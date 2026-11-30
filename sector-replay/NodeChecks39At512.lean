/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots39
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection39valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (581+t.val) = true := by decide +kernel
theorem projection39valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (597+t.val) = true := by decide +kernel
theorem projection39valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (613+t.val) = true := by decide +kernel
theorem projection39valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (629+t.val) = true := by decide +kernel
theorem projection39valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (645+t.val) = true := by decide +kernel
theorem projection39valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (661+t.val) = true := by decide +kernel
theorem projection39valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (677+t.val) = true := by decide +kernel
theorem projection39valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (693+t.val) = true := by decide +kernel
end Smale7.C07
