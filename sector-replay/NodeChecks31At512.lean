/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots31
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection31valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (581+t.val) = true := by decide +kernel
theorem projection31valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (597+t.val) = true := by decide +kernel
theorem projection31valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (613+t.val) = true := by decide +kernel
theorem projection31valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (629+t.val) = true := by decide +kernel
theorem projection31valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (645+t.val) = true := by decide +kernel
theorem projection31valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (661+t.val) = true := by decide +kernel
theorem projection31valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (677+t.val) = true := by decide +kernel
theorem projection31valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (693+t.val) = true := by decide +kernel
end Smale7.C07
