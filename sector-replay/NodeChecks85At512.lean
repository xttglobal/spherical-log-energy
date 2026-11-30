/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (581+t.val) = true := by decide +kernel
theorem projection85valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (597+t.val) = true := by decide +kernel
theorem projection85valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (613+t.val) = true := by decide +kernel
theorem projection85valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (629+t.val) = true := by decide +kernel
theorem projection85valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (645+t.val) = true := by decide +kernel
theorem projection85valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (661+t.val) = true := by decide +kernel
theorem projection85valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (677+t.val) = true := by decide +kernel
theorem projection85valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (693+t.val) = true := by decide +kernel
end Smale7.C07
