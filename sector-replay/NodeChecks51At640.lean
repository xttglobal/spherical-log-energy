/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots51
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection51valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (709+t.val) = true := by decide +kernel
theorem projection51valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (725+t.val) = true := by decide +kernel
theorem projection51valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (741+t.val) = true := by decide +kernel
theorem projection51valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (757+t.val) = true := by decide +kernel
theorem projection51valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (773+t.val) = true := by decide +kernel
theorem projection51valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (789+t.val) = true := by decide +kernel
theorem projection51valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (805+t.val) = true := by decide +kernel
theorem projection51valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (821+t.val) = true := by decide +kernel
end Smale7.C07
