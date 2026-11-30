/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (709+t.val) = true := by decide +kernel
theorem projection83valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (725+t.val) = true := by decide +kernel
theorem projection83valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (741+t.val) = true := by decide +kernel
theorem projection83valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (757+t.val) = true := by decide +kernel
theorem projection83valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (773+t.val) = true := by decide +kernel
theorem projection83valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (789+t.val) = true := by decide +kernel
theorem projection83valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (805+t.val) = true := by decide +kernel
theorem projection83valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (821+t.val) = true := by decide +kernel
end Smale7.C07
