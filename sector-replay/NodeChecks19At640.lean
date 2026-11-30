/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots19
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection19valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (709+t.val) = true := by decide +kernel
theorem projection19valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (725+t.val) = true := by decide +kernel
theorem projection19valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (741+t.val) = true := by decide +kernel
theorem projection19valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (757+t.val) = true := by decide +kernel
theorem projection19valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (773+t.val) = true := by decide +kernel
theorem projection19valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (789+t.val) = true := by decide +kernel
theorem projection19valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (805+t.val) = true := by decide +kernel
theorem projection19valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (821+t.val) = true := by decide +kernel
end Smale7.C07
