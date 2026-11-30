/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots88
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection88valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (581+t.val) = true := by decide +kernel
theorem projection88valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (597+t.val) = true := by decide +kernel
theorem projection88valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (613+t.val) = true := by decide +kernel
theorem projection88valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (629+t.val) = true := by decide +kernel
theorem projection88valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (645+t.val) = true := by decide +kernel
theorem projection88valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (661+t.val) = true := by decide +kernel
theorem projection88valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (677+t.val) = true := by decide +kernel
theorem projection88valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (693+t.val) = true := by decide +kernel
end Smale7.C07
