/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots44
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection44valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (581+t.val) = true := by decide +kernel
theorem projection44valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (597+t.val) = true := by decide +kernel
theorem projection44valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (613+t.val) = true := by decide +kernel
theorem projection44valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (629+t.val) = true := by decide +kernel
theorem projection44valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (645+t.val) = true := by decide +kernel
theorem projection44valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (661+t.val) = true := by decide +kernel
theorem projection44valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (677+t.val) = true := by decide +kernel
theorem projection44valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (693+t.val) = true := by decide +kernel
end Smale7.C07
