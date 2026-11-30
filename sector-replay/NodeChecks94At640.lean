/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots94
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection94valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (709+t.val) = true := by decide +kernel
theorem projection94valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (725+t.val) = true := by decide +kernel
theorem projection94valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (741+t.val) = true := by decide +kernel
theorem projection94valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (757+t.val) = true := by decide +kernel
theorem projection94valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (773+t.val) = true := by decide +kernel
theorem projection94valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (789+t.val) = true := by decide +kernel
theorem projection94valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (805+t.val) = true := by decide +kernel
theorem projection94valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap94 (821+t.val) = true := by decide +kernel
end Smale7.C07
