/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots3
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection3valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (709+t.val) = true := by decide +kernel
theorem projection3valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (725+t.val) = true := by decide +kernel
theorem projection3valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (741+t.val) = true := by decide +kernel
theorem projection3valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (757+t.val) = true := by decide +kernel
theorem projection3valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (773+t.val) = true := by decide +kernel
theorem projection3valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (789+t.val) = true := by decide +kernel
theorem projection3valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (805+t.val) = true := by decide +kernel
theorem projection3valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap3 (821+t.val) = true := by decide +kernel
end Smale7.C07
