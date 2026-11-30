/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots86
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection86valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (581+t.val) = true := by decide +kernel
theorem projection86valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (597+t.val) = true := by decide +kernel
theorem projection86valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (613+t.val) = true := by decide +kernel
theorem projection86valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (629+t.val) = true := by decide +kernel
theorem projection86valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (645+t.val) = true := by decide +kernel
theorem projection86valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (661+t.val) = true := by decide +kernel
theorem projection86valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (677+t.val) = true := by decide +kernel
theorem projection86valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (693+t.val) = true := by decide +kernel
end Smale7.C07
