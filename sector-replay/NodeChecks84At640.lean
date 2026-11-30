/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (709+t.val) = true := by decide +kernel
theorem projection84valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (725+t.val) = true := by decide +kernel
theorem projection84valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (741+t.val) = true := by decide +kernel
theorem projection84valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (757+t.val) = true := by decide +kernel
theorem projection84valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (773+t.val) = true := by decide +kernel
theorem projection84valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (789+t.val) = true := by decide +kernel
theorem projection84valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (805+t.val) = true := by decide +kernel
theorem projection84valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (821+t.val) = true := by decide +kernel
end Smale7.C07
