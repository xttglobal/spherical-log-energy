/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots32
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection32valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (581+t.val) = true := by decide +kernel
theorem projection32valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (597+t.val) = true := by decide +kernel
theorem projection32valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (613+t.val) = true := by decide +kernel
theorem projection32valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (629+t.val) = true := by decide +kernel
theorem projection32valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (645+t.val) = true := by decide +kernel
theorem projection32valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (661+t.val) = true := by decide +kernel
theorem projection32valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (677+t.val) = true := by decide +kernel
theorem projection32valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (693+t.val) = true := by decide +kernel
end Smale7.C07
