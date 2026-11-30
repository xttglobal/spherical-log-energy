/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots29
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection29valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (581+t.val) = true := by decide +kernel
theorem projection29valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (597+t.val) = true := by decide +kernel
theorem projection29valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (613+t.val) = true := by decide +kernel
theorem projection29valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (629+t.val) = true := by decide +kernel
theorem projection29valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (645+t.val) = true := by decide +kernel
theorem projection29valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (661+t.val) = true := by decide +kernel
theorem projection29valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (677+t.val) = true := by decide +kernel
theorem projection29valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (693+t.val) = true := by decide +kernel
end Smale7.C07
