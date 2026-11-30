/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots66
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection66valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (581+t.val) = true := by decide +kernel
theorem projection66valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (597+t.val) = true := by decide +kernel
theorem projection66valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (613+t.val) = true := by decide +kernel
theorem projection66valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (629+t.val) = true := by decide +kernel
theorem projection66valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (645+t.val) = true := by decide +kernel
theorem projection66valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (661+t.val) = true := by decide +kernel
theorem projection66valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (677+t.val) = true := by decide +kernel
theorem projection66valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (693+t.val) = true := by decide +kernel
end Smale7.C07
