/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots38
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection38valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (581+t.val) = true := by decide +kernel
theorem projection38valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (597+t.val) = true := by decide +kernel
theorem projection38valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (613+t.val) = true := by decide +kernel
theorem projection38valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (629+t.val) = true := by decide +kernel
theorem projection38valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (645+t.val) = true := by decide +kernel
theorem projection38valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (661+t.val) = true := by decide +kernel
theorem projection38valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (677+t.val) = true := by decide +kernel
theorem projection38valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap38 (693+t.val) = true := by decide +kernel
end Smale7.C07
