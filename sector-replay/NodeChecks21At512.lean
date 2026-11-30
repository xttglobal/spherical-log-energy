/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots21
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection21valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (581+t.val) = true := by decide +kernel
theorem projection21valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (597+t.val) = true := by decide +kernel
theorem projection21valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (613+t.val) = true := by decide +kernel
theorem projection21valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (629+t.val) = true := by decide +kernel
theorem projection21valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (645+t.val) = true := by decide +kernel
theorem projection21valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (661+t.val) = true := by decide +kernel
theorem projection21valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (677+t.val) = true := by decide +kernel
theorem projection21valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (693+t.val) = true := by decide +kernel
end Smale7.C07
