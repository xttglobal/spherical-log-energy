/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots28
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection28valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (581+t.val) = true := by decide +kernel
theorem projection28valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (597+t.val) = true := by decide +kernel
theorem projection28valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (613+t.val) = true := by decide +kernel
theorem projection28valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (629+t.val) = true := by decide +kernel
theorem projection28valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (645+t.val) = true := by decide +kernel
theorem projection28valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (661+t.val) = true := by decide +kernel
theorem projection28valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (677+t.val) = true := by decide +kernel
theorem projection28valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (693+t.val) = true := by decide +kernel
end Smale7.C07
