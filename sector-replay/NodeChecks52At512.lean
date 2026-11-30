/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots52
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection52valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (581+t.val) = true := by decide +kernel
theorem projection52valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (597+t.val) = true := by decide +kernel
theorem projection52valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (613+t.val) = true := by decide +kernel
theorem projection52valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (629+t.val) = true := by decide +kernel
theorem projection52valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (645+t.val) = true := by decide +kernel
theorem projection52valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (661+t.val) = true := by decide +kernel
theorem projection52valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (677+t.val) = true := by decide +kernel
theorem projection52valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (693+t.val) = true := by decide +kernel
end Smale7.C07
