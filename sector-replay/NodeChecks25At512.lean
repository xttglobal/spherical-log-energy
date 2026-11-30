/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots25
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection25valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (581+t.val) = true := by decide +kernel
theorem projection25valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (597+t.val) = true := by decide +kernel
theorem projection25valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (613+t.val) = true := by decide +kernel
theorem projection25valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (629+t.val) = true := by decide +kernel
theorem projection25valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (645+t.val) = true := by decide +kernel
theorem projection25valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (661+t.val) = true := by decide +kernel
theorem projection25valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (677+t.val) = true := by decide +kernel
theorem projection25valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (693+t.val) = true := by decide +kernel
end Smale7.C07
