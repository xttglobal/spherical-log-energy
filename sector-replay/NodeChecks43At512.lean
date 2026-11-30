/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots43
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection43valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (581+t.val) = true := by decide +kernel
theorem projection43valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (597+t.val) = true := by decide +kernel
theorem projection43valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (613+t.val) = true := by decide +kernel
theorem projection43valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (629+t.val) = true := by decide +kernel
theorem projection43valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (645+t.val) = true := by decide +kernel
theorem projection43valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (661+t.val) = true := by decide +kernel
theorem projection43valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (677+t.val) = true := by decide +kernel
theorem projection43valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (693+t.val) = true := by decide +kernel
end Smale7.C07
