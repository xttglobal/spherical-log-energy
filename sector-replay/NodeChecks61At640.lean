/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots61
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection61valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (709+t.val) = true := by decide +kernel
theorem projection61valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (725+t.val) = true := by decide +kernel
theorem projection61valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (741+t.val) = true := by decide +kernel
theorem projection61valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (757+t.val) = true := by decide +kernel
theorem projection61valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (773+t.val) = true := by decide +kernel
theorem projection61valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (789+t.val) = true := by decide +kernel
theorem projection61valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (805+t.val) = true := by decide +kernel
theorem projection61valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (821+t.val) = true := by decide +kernel
end Smale7.C07
