/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots64
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection64valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (581+t.val) = true := by decide +kernel
theorem projection64valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (597+t.val) = true := by decide +kernel
theorem projection64valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (613+t.val) = true := by decide +kernel
theorem projection64valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (629+t.val) = true := by decide +kernel
theorem projection64valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (645+t.val) = true := by decide +kernel
theorem projection64valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (661+t.val) = true := by decide +kernel
theorem projection64valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (677+t.val) = true := by decide +kernel
theorem projection64valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (693+t.val) = true := by decide +kernel
end Smale7.C07
