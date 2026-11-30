/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (581+t.val) = true := by decide +kernel
theorem projection80valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (597+t.val) = true := by decide +kernel
theorem projection80valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (613+t.val) = true := by decide +kernel
theorem projection80valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (629+t.val) = true := by decide +kernel
theorem projection80valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (645+t.val) = true := by decide +kernel
theorem projection80valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (661+t.val) = true := by decide +kernel
theorem projection80valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (677+t.val) = true := by decide +kernel
theorem projection80valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (693+t.val) = true := by decide +kernel
end Smale7.C07
