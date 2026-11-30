/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots12
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection12valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (709+t.val) = true := by decide +kernel
theorem projection12valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (725+t.val) = true := by decide +kernel
theorem projection12valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (741+t.val) = true := by decide +kernel
theorem projection12valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (757+t.val) = true := by decide +kernel
theorem projection12valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (773+t.val) = true := by decide +kernel
theorem projection12valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (789+t.val) = true := by decide +kernel
theorem projection12valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (805+t.val) = true := by decide +kernel
theorem projection12valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap12 (821+t.val) = true := by decide +kernel
end Smale7.C07
