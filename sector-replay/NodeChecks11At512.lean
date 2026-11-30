/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots11
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection11valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (581+t.val) = true := by decide +kernel
theorem projection11valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (597+t.val) = true := by decide +kernel
theorem projection11valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (613+t.val) = true := by decide +kernel
theorem projection11valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (629+t.val) = true := by decide +kernel
theorem projection11valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (645+t.val) = true := by decide +kernel
theorem projection11valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (661+t.val) = true := by decide +kernel
theorem projection11valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (677+t.val) = true := by decide +kernel
theorem projection11valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (693+t.val) = true := by decide +kernel
end Smale7.C07
