/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots18
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection18valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (709+t.val) = true := by decide +kernel
theorem projection18valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (725+t.val) = true := by decide +kernel
theorem projection18valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (741+t.val) = true := by decide +kernel
theorem projection18valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (757+t.val) = true := by decide +kernel
theorem projection18valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (773+t.val) = true := by decide +kernel
theorem projection18valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (789+t.val) = true := by decide +kernel
theorem projection18valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (805+t.val) = true := by decide +kernel
theorem projection18valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap18 (821+t.val) = true := by decide +kernel
end Smale7.C07
