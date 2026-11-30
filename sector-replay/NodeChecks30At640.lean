/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (709+t.val) = true := by decide +kernel
theorem projection30valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (725+t.val) = true := by decide +kernel
theorem projection30valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (741+t.val) = true := by decide +kernel
theorem projection30valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (757+t.val) = true := by decide +kernel
theorem projection30valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (773+t.val) = true := by decide +kernel
theorem projection30valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (789+t.val) = true := by decide +kernel
theorem projection30valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (805+t.val) = true := by decide +kernel
theorem projection30valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (821+t.val) = true := by decide +kernel
end Smale7.C07
