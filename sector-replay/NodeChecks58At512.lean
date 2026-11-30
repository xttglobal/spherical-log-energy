/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots58
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection58valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (581+t.val) = true := by decide +kernel
theorem projection58valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (597+t.val) = true := by decide +kernel
theorem projection58valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (613+t.val) = true := by decide +kernel
theorem projection58valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (629+t.val) = true := by decide +kernel
theorem projection58valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (645+t.val) = true := by decide +kernel
theorem projection58valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (661+t.val) = true := by decide +kernel
theorem projection58valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (677+t.val) = true := by decide +kernel
theorem projection58valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (693+t.val) = true := by decide +kernel
end Smale7.C07
