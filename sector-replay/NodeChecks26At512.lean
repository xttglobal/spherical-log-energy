/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots26
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection26valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (581+t.val) = true := by decide +kernel
theorem projection26valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (597+t.val) = true := by decide +kernel
theorem projection26valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (613+t.val) = true := by decide +kernel
theorem projection26valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (629+t.val) = true := by decide +kernel
theorem projection26valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (645+t.val) = true := by decide +kernel
theorem projection26valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (661+t.val) = true := by decide +kernel
theorem projection26valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (677+t.val) = true := by decide +kernel
theorem projection26valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (693+t.val) = true := by decide +kernel
end Smale7.C07
