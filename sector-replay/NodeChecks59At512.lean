/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots59
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection59valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (581+t.val) = true := by decide +kernel
theorem projection59valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (597+t.val) = true := by decide +kernel
theorem projection59valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (613+t.val) = true := by decide +kernel
theorem projection59valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (629+t.val) = true := by decide +kernel
theorem projection59valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (645+t.val) = true := by decide +kernel
theorem projection59valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (661+t.val) = true := by decide +kernel
theorem projection59valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (677+t.val) = true := by decide +kernel
theorem projection59valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (693+t.val) = true := by decide +kernel
end Smale7.C07
