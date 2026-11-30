/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots19
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection19valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (581+t.val) = true := by decide +kernel
theorem projection19valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (597+t.val) = true := by decide +kernel
theorem projection19valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (613+t.val) = true := by decide +kernel
theorem projection19valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (629+t.val) = true := by decide +kernel
theorem projection19valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (645+t.val) = true := by decide +kernel
theorem projection19valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (661+t.val) = true := by decide +kernel
theorem projection19valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (677+t.val) = true := by decide +kernel
theorem projection19valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (693+t.val) = true := by decide +kernel
end Smale7.C07
