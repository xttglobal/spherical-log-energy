/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (581+t.val) = true := by decide +kernel
theorem projection40valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (597+t.val) = true := by decide +kernel
theorem projection40valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (613+t.val) = true := by decide +kernel
theorem projection40valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (629+t.val) = true := by decide +kernel
theorem projection40valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (645+t.val) = true := by decide +kernel
theorem projection40valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (661+t.val) = true := by decide +kernel
theorem projection40valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (677+t.val) = true := by decide +kernel
theorem projection40valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (693+t.val) = true := by decide +kernel
end Smale7.C07
