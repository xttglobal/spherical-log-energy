/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (581+t.val) = true := by decide +kernel
theorem projection3valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (597+t.val) = true := by decide +kernel
theorem projection3valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (613+t.val) = true := by decide +kernel
theorem projection3valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (629+t.val) = true := by decide +kernel
theorem projection3valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (645+t.val) = true := by decide +kernel
theorem projection3valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (661+t.val) = true := by decide +kernel
theorem projection3valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (677+t.val) = true := by decide +kernel
theorem projection3valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (693+t.val) = true := by decide +kernel
end Smale7.C07
