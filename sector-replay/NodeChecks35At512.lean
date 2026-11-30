/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots35
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection35valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (581+t.val) = true := by decide +kernel
theorem projection35valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (597+t.val) = true := by decide +kernel
theorem projection35valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (613+t.val) = true := by decide +kernel
theorem projection35valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (629+t.val) = true := by decide +kernel
theorem projection35valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (645+t.val) = true := by decide +kernel
theorem projection35valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (661+t.val) = true := by decide +kernel
theorem projection35valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (677+t.val) = true := by decide +kernel
theorem projection35valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (693+t.val) = true := by decide +kernel
end Smale7.C07
