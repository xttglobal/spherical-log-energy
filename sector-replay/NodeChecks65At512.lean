/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (581+t.val) = true := by decide +kernel
theorem projection65valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (597+t.val) = true := by decide +kernel
theorem projection65valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (613+t.val) = true := by decide +kernel
theorem projection65valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (629+t.val) = true := by decide +kernel
theorem projection65valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (645+t.val) = true := by decide +kernel
theorem projection65valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (661+t.val) = true := by decide +kernel
theorem projection65valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (677+t.val) = true := by decide +kernel
theorem projection65valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (693+t.val) = true := by decide +kernel
end Smale7.C07
