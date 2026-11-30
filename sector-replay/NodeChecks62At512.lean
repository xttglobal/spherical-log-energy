/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots62
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection62valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (581+t.val) = true := by decide +kernel
theorem projection62valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (597+t.val) = true := by decide +kernel
theorem projection62valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (613+t.val) = true := by decide +kernel
theorem projection62valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (629+t.val) = true := by decide +kernel
theorem projection62valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (645+t.val) = true := by decide +kernel
theorem projection62valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (661+t.val) = true := by decide +kernel
theorem projection62valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (677+t.val) = true := by decide +kernel
theorem projection62valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (693+t.val) = true := by decide +kernel
end Smale7.C07
