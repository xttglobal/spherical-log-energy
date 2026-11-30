/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots20
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection20valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (581+t.val) = true := by decide +kernel
theorem projection20valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (597+t.val) = true := by decide +kernel
theorem projection20valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (613+t.val) = true := by decide +kernel
theorem projection20valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (629+t.val) = true := by decide +kernel
theorem projection20valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (645+t.val) = true := by decide +kernel
theorem projection20valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (661+t.val) = true := by decide +kernel
theorem projection20valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (677+t.val) = true := by decide +kernel
theorem projection20valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (693+t.val) = true := by decide +kernel
end Smale7.C07
