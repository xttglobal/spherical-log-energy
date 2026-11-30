/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (581+t.val) = true := by decide +kernel
theorem projection70valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (597+t.val) = true := by decide +kernel
theorem projection70valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (613+t.val) = true := by decide +kernel
theorem projection70valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (629+t.val) = true := by decide +kernel
theorem projection70valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (645+t.val) = true := by decide +kernel
theorem projection70valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (661+t.val) = true := by decide +kernel
theorem projection70valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (677+t.val) = true := by decide +kernel
theorem projection70valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (693+t.val) = true := by decide +kernel
end Smale7.C07
