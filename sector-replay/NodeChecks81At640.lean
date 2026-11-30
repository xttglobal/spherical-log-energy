/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots81
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection81valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (709+t.val) = true := by decide +kernel
theorem projection81valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (725+t.val) = true := by decide +kernel
theorem projection81valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (741+t.val) = true := by decide +kernel
theorem projection81valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (757+t.val) = true := by decide +kernel
theorem projection81valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (773+t.val) = true := by decide +kernel
theorem projection81valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (789+t.val) = true := by decide +kernel
theorem projection81valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (805+t.val) = true := by decide +kernel
theorem projection81valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap81 (821+t.val) = true := by decide +kernel
end Smale7.C07
