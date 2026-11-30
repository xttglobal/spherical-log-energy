/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots2
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection2valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (709+t.val) = true := by decide +kernel
theorem projection2valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (725+t.val) = true := by decide +kernel
theorem projection2valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (741+t.val) = true := by decide +kernel
theorem projection2valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (757+t.val) = true := by decide +kernel
theorem projection2valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (773+t.val) = true := by decide +kernel
theorem projection2valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (789+t.val) = true := by decide +kernel
theorem projection2valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (805+t.val) = true := by decide +kernel
theorem projection2valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap2 (821+t.val) = true := by decide +kernel
end Smale7.C07
