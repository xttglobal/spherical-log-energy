/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots95
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection95valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (709+t.val) = true := by decide +kernel
theorem projection95valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (725+t.val) = true := by decide +kernel
theorem projection95valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (741+t.val) = true := by decide +kernel
theorem projection95valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (757+t.val) = true := by decide +kernel
theorem projection95valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (773+t.val) = true := by decide +kernel
theorem projection95valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (789+t.val) = true := by decide +kernel
theorem projection95valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (805+t.val) = true := by decide +kernel
theorem projection95valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (821+t.val) = true := by decide +kernel
end Smale7.C07
