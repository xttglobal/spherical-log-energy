/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (581+t.val) = true := by decide +kernel
theorem projection60valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (597+t.val) = true := by decide +kernel
theorem projection60valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (613+t.val) = true := by decide +kernel
theorem projection60valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (629+t.val) = true := by decide +kernel
theorem projection60valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (645+t.val) = true := by decide +kernel
theorem projection60valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (661+t.val) = true := by decide +kernel
theorem projection60valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (677+t.val) = true := by decide +kernel
theorem projection60valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (693+t.val) = true := by decide +kernel
end Smale7.C07
