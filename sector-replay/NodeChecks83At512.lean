/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (581+t.val) = true := by decide +kernel
theorem projection83valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (597+t.val) = true := by decide +kernel
theorem projection83valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (613+t.val) = true := by decide +kernel
theorem projection83valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (629+t.val) = true := by decide +kernel
theorem projection83valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (645+t.val) = true := by decide +kernel
theorem projection83valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (661+t.val) = true := by decide +kernel
theorem projection83valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (677+t.val) = true := by decide +kernel
theorem projection83valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (693+t.val) = true := by decide +kernel
end Smale7.C07
