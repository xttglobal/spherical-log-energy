/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots90
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection90valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (581+t.val) = true := by decide +kernel
theorem projection90valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (597+t.val) = true := by decide +kernel
theorem projection90valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (613+t.val) = true := by decide +kernel
theorem projection90valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (629+t.val) = true := by decide +kernel
theorem projection90valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (645+t.val) = true := by decide +kernel
theorem projection90valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (661+t.val) = true := by decide +kernel
theorem projection90valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (677+t.val) = true := by decide +kernel
theorem projection90valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (693+t.val) = true := by decide +kernel
end Smale7.C07
