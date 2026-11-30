/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots61
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection61valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (581+t.val) = true := by decide +kernel
theorem projection61valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (597+t.val) = true := by decide +kernel
theorem projection61valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (613+t.val) = true := by decide +kernel
theorem projection61valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (629+t.val) = true := by decide +kernel
theorem projection61valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (645+t.val) = true := by decide +kernel
theorem projection61valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (661+t.val) = true := by decide +kernel
theorem projection61valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (677+t.val) = true := by decide +kernel
theorem projection61valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (693+t.val) = true := by decide +kernel
end Smale7.C07
