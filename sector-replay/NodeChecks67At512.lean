/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots67
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection67valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (581+t.val) = true := by decide +kernel
theorem projection67valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (597+t.val) = true := by decide +kernel
theorem projection67valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (613+t.val) = true := by decide +kernel
theorem projection67valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (629+t.val) = true := by decide +kernel
theorem projection67valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (645+t.val) = true := by decide +kernel
theorem projection67valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (661+t.val) = true := by decide +kernel
theorem projection67valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (677+t.val) = true := by decide +kernel
theorem projection67valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap67 (693+t.val) = true := by decide +kernel
end Smale7.C07
