/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots4
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection4valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (581+t.val) = true := by decide +kernel
theorem projection4valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (597+t.val) = true := by decide +kernel
theorem projection4valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (613+t.val) = true := by decide +kernel
theorem projection4valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (629+t.val) = true := by decide +kernel
theorem projection4valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (645+t.val) = true := by decide +kernel
theorem projection4valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (661+t.val) = true := by decide +kernel
theorem projection4valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (677+t.val) = true := by decide +kernel
theorem projection4valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (693+t.val) = true := by decide +kernel
end Smale7.C07
