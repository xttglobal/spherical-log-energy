/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots75
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection75valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (581+t.val) = true := by decide +kernel
theorem projection75valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (597+t.val) = true := by decide +kernel
theorem projection75valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (613+t.val) = true := by decide +kernel
theorem projection75valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (629+t.val) = true := by decide +kernel
theorem projection75valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (645+t.val) = true := by decide +kernel
theorem projection75valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (661+t.val) = true := by decide +kernel
theorem projection75valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (677+t.val) = true := by decide +kernel
theorem projection75valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (693+t.val) = true := by decide +kernel
end Smale7.C07
