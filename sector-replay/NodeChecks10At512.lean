/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots10
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection10valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (581+t.val) = true := by decide +kernel
theorem projection10valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (597+t.val) = true := by decide +kernel
theorem projection10valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (613+t.val) = true := by decide +kernel
theorem projection10valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (629+t.val) = true := by decide +kernel
theorem projection10valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (645+t.val) = true := by decide +kernel
theorem projection10valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (661+t.val) = true := by decide +kernel
theorem projection10valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (677+t.val) = true := by decide +kernel
theorem projection10valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (693+t.val) = true := by decide +kernel
end Smale7.C07
