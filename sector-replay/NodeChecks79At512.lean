/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots79
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection79valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (581+t.val) = true := by decide +kernel
theorem projection79valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (597+t.val) = true := by decide +kernel
theorem projection79valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (613+t.val) = true := by decide +kernel
theorem projection79valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (629+t.val) = true := by decide +kernel
theorem projection79valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (645+t.val) = true := by decide +kernel
theorem projection79valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (661+t.val) = true := by decide +kernel
theorem projection79valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (677+t.val) = true := by decide +kernel
theorem projection79valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (693+t.val) = true := by decide +kernel
end Smale7.C07
