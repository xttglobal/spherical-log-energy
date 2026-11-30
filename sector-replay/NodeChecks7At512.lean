/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (581+t.val) = true := by decide +kernel
theorem projection7valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (597+t.val) = true := by decide +kernel
theorem projection7valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (613+t.val) = true := by decide +kernel
theorem projection7valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (629+t.val) = true := by decide +kernel
theorem projection7valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (645+t.val) = true := by decide +kernel
theorem projection7valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (661+t.val) = true := by decide +kernel
theorem projection7valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (677+t.val) = true := by decide +kernel
theorem projection7valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (693+t.val) = true := by decide +kernel
end Smale7.C07
