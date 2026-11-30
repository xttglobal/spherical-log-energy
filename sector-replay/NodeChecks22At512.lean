/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots22
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection22valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (581+t.val) = true := by decide +kernel
theorem projection22valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (597+t.val) = true := by decide +kernel
theorem projection22valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (613+t.val) = true := by decide +kernel
theorem projection22valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (629+t.val) = true := by decide +kernel
theorem projection22valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (645+t.val) = true := by decide +kernel
theorem projection22valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (661+t.val) = true := by decide +kernel
theorem projection22valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (677+t.val) = true := by decide +kernel
theorem projection22valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (693+t.val) = true := by decide +kernel
end Smale7.C07
