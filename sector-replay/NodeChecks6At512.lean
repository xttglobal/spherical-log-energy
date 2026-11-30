/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots6
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection6valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (581+t.val) = true := by decide +kernel
theorem projection6valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (597+t.val) = true := by decide +kernel
theorem projection6valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (613+t.val) = true := by decide +kernel
theorem projection6valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (629+t.val) = true := by decide +kernel
theorem projection6valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (645+t.val) = true := by decide +kernel
theorem projection6valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (661+t.val) = true := by decide +kernel
theorem projection6valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (677+t.val) = true := by decide +kernel
theorem projection6valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (693+t.val) = true := by decide +kernel
end Smale7.C07
