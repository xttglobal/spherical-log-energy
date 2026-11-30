/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots82
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection82valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (581+t.val) = true := by decide +kernel
theorem projection82valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (597+t.val) = true := by decide +kernel
theorem projection82valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (613+t.val) = true := by decide +kernel
theorem projection82valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (629+t.val) = true := by decide +kernel
theorem projection82valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (645+t.val) = true := by decide +kernel
theorem projection82valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (661+t.val) = true := by decide +kernel
theorem projection82valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (677+t.val) = true := by decide +kernel
theorem projection82valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (693+t.val) = true := by decide +kernel
end Smale7.C07
