/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (581+t.val) = true := by decide +kernel
theorem projection2valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (597+t.val) = true := by decide +kernel
theorem projection2valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (613+t.val) = true := by decide +kernel
theorem projection2valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (629+t.val) = true := by decide +kernel
theorem projection2valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (645+t.val) = true := by decide +kernel
theorem projection2valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (661+t.val) = true := by decide +kernel
theorem projection2valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (677+t.val) = true := by decide +kernel
theorem projection2valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (693+t.val) = true := by decide +kernel
end Smale7.C07
