/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots51
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection51valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (581+t.val) = true := by decide +kernel
theorem projection51valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (597+t.val) = true := by decide +kernel
theorem projection51valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (613+t.val) = true := by decide +kernel
theorem projection51valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (629+t.val) = true := by decide +kernel
theorem projection51valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (645+t.val) = true := by decide +kernel
theorem projection51valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (661+t.val) = true := by decide +kernel
theorem projection51valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (677+t.val) = true := by decide +kernel
theorem projection51valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (693+t.val) = true := by decide +kernel
end Smale7.C07
