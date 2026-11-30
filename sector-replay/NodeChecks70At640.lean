/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (709+t.val) = true := by decide +kernel
theorem projection70valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (725+t.val) = true := by decide +kernel
theorem projection70valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (741+t.val) = true := by decide +kernel
theorem projection70valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (757+t.val) = true := by decide +kernel
theorem projection70valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (773+t.val) = true := by decide +kernel
theorem projection70valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (789+t.val) = true := by decide +kernel
theorem projection70valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (805+t.val) = true := by decide +kernel
theorem projection70valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (821+t.val) = true := by decide +kernel
end Smale7.C07
