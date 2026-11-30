/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots95
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection95valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (581+t.val) = true := by decide +kernel
theorem projection95valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (597+t.val) = true := by decide +kernel
theorem projection95valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (613+t.val) = true := by decide +kernel
theorem projection95valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (629+t.val) = true := by decide +kernel
theorem projection95valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (645+t.val) = true := by decide +kernel
theorem projection95valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (661+t.val) = true := by decide +kernel
theorem projection95valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (677+t.val) = true := by decide +kernel
theorem projection95valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (693+t.val) = true := by decide +kernel
end Smale7.C07
