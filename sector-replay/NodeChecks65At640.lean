/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (709+t.val) = true := by decide +kernel
theorem projection65valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (725+t.val) = true := by decide +kernel
theorem projection65valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (741+t.val) = true := by decide +kernel
theorem projection65valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (757+t.val) = true := by decide +kernel
theorem projection65valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (773+t.val) = true := by decide +kernel
theorem projection65valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (789+t.val) = true := by decide +kernel
theorem projection65valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (805+t.val) = true := by decide +kernel
theorem projection65valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (821+t.val) = true := by decide +kernel
end Smale7.C07
