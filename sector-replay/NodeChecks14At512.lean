/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots14
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection14valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (581+t.val) = true := by decide +kernel
theorem projection14valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (597+t.val) = true := by decide +kernel
theorem projection14valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (613+t.val) = true := by decide +kernel
theorem projection14valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (629+t.val) = true := by decide +kernel
theorem projection14valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (645+t.val) = true := by decide +kernel
theorem projection14valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (661+t.val) = true := by decide +kernel
theorem projection14valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (677+t.val) = true := by decide +kernel
theorem projection14valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (693+t.val) = true := by decide +kernel
end Smale7.C07
