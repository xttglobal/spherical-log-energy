/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots16
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection16valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (709+t.val) = true := by decide +kernel
theorem projection16valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (725+t.val) = true := by decide +kernel
theorem projection16valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (741+t.val) = true := by decide +kernel
theorem projection16valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (757+t.val) = true := by decide +kernel
theorem projection16valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (773+t.val) = true := by decide +kernel
theorem projection16valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (789+t.val) = true := by decide +kernel
theorem projection16valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (805+t.val) = true := by decide +kernel
theorem projection16valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (821+t.val) = true := by decide +kernel
end Smale7.C07
