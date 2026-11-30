/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots45
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection45valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (581+t.val) = true := by decide +kernel
theorem projection45valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (597+t.val) = true := by decide +kernel
theorem projection45valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (613+t.val) = true := by decide +kernel
theorem projection45valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (629+t.val) = true := by decide +kernel
theorem projection45valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (645+t.val) = true := by decide +kernel
theorem projection45valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (661+t.val) = true := by decide +kernel
theorem projection45valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (677+t.val) = true := by decide +kernel
theorem projection45valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (693+t.val) = true := by decide +kernel
end Smale7.C07
