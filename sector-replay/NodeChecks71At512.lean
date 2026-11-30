/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots71
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection71valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (581+t.val) = true := by decide +kernel
theorem projection71valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (597+t.val) = true := by decide +kernel
theorem projection71valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (613+t.val) = true := by decide +kernel
theorem projection71valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (629+t.val) = true := by decide +kernel
theorem projection71valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (645+t.val) = true := by decide +kernel
theorem projection71valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (661+t.val) = true := by decide +kernel
theorem projection71valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (677+t.val) = true := by decide +kernel
theorem projection71valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (693+t.val) = true := by decide +kernel
end Smale7.C07
