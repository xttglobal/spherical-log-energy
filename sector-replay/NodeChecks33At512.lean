/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots33
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection33valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (581+t.val) = true := by decide +kernel
theorem projection33valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (597+t.val) = true := by decide +kernel
theorem projection33valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (613+t.val) = true := by decide +kernel
theorem projection33valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (629+t.val) = true := by decide +kernel
theorem projection33valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (645+t.val) = true := by decide +kernel
theorem projection33valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (661+t.val) = true := by decide +kernel
theorem projection33valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (677+t.val) = true := by decide +kernel
theorem projection33valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (693+t.val) = true := by decide +kernel
end Smale7.C07
