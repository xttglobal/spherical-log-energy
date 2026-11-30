/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (581+t.val) = true := by decide +kernel
theorem projection30valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (597+t.val) = true := by decide +kernel
theorem projection30valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (613+t.val) = true := by decide +kernel
theorem projection30valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (629+t.val) = true := by decide +kernel
theorem projection30valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (645+t.val) = true := by decide +kernel
theorem projection30valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (661+t.val) = true := by decide +kernel
theorem projection30valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (677+t.val) = true := by decide +kernel
theorem projection30valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (693+t.val) = true := by decide +kernel
end Smale7.C07
