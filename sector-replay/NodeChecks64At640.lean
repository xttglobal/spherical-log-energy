/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots64
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection64valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (709+t.val) = true := by decide +kernel
theorem projection64valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (725+t.val) = true := by decide +kernel
theorem projection64valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (741+t.val) = true := by decide +kernel
theorem projection64valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (757+t.val) = true := by decide +kernel
theorem projection64valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (773+t.val) = true := by decide +kernel
theorem projection64valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (789+t.val) = true := by decide +kernel
theorem projection64valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (805+t.val) = true := by decide +kernel
theorem projection64valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap64 (821+t.val) = true := by decide +kernel
end Smale7.C07
