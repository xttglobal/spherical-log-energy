/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots23
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection23valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (581+t.val) = true := by decide +kernel
theorem projection23valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (597+t.val) = true := by decide +kernel
theorem projection23valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (613+t.val) = true := by decide +kernel
theorem projection23valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (629+t.val) = true := by decide +kernel
theorem projection23valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (645+t.val) = true := by decide +kernel
theorem projection23valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (661+t.val) = true := by decide +kernel
theorem projection23valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (677+t.val) = true := by decide +kernel
theorem projection23valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (693+t.val) = true := by decide +kernel
end Smale7.C07
