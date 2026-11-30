/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots78
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection78valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (581+t.val) = true := by decide +kernel
theorem projection78valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (597+t.val) = true := by decide +kernel
theorem projection78valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (613+t.val) = true := by decide +kernel
theorem projection78valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (629+t.val) = true := by decide +kernel
theorem projection78valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (645+t.val) = true := by decide +kernel
theorem projection78valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (661+t.val) = true := by decide +kernel
theorem projection78valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (677+t.val) = true := by decide +kernel
theorem projection78valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (693+t.val) = true := by decide +kernel
end Smale7.C07
