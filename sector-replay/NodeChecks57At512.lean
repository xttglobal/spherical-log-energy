/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots57
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection57valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (581+t.val) = true := by decide +kernel
theorem projection57valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (597+t.val) = true := by decide +kernel
theorem projection57valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (613+t.val) = true := by decide +kernel
theorem projection57valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (629+t.val) = true := by decide +kernel
theorem projection57valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (645+t.val) = true := by decide +kernel
theorem projection57valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (661+t.val) = true := by decide +kernel
theorem projection57valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (677+t.val) = true := by decide +kernel
theorem projection57valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (693+t.val) = true := by decide +kernel
end Smale7.C07
