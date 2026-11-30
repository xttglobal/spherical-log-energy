/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots74
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection74valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (581+t.val) = true := by decide +kernel
theorem projection74valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (597+t.val) = true := by decide +kernel
theorem projection74valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (613+t.val) = true := by decide +kernel
theorem projection74valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (629+t.val) = true := by decide +kernel
theorem projection74valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (645+t.val) = true := by decide +kernel
theorem projection74valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (661+t.val) = true := by decide +kernel
theorem projection74valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (677+t.val) = true := by decide +kernel
theorem projection74valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (693+t.val) = true := by decide +kernel
end Smale7.C07
