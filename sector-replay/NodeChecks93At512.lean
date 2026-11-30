/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (581+t.val) = true := by decide +kernel
theorem projection93valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (597+t.val) = true := by decide +kernel
theorem projection93valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (613+t.val) = true := by decide +kernel
theorem projection93valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (629+t.val) = true := by decide +kernel
theorem projection93valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (645+t.val) = true := by decide +kernel
theorem projection93valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (661+t.val) = true := by decide +kernel
theorem projection93valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (677+t.val) = true := by decide +kernel
theorem projection93valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (693+t.val) = true := by decide +kernel
end Smale7.C07
