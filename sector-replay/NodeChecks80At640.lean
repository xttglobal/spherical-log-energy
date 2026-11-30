/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (709+t.val) = true := by decide +kernel
theorem projection80valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (725+t.val) = true := by decide +kernel
theorem projection80valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (741+t.val) = true := by decide +kernel
theorem projection80valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (757+t.val) = true := by decide +kernel
theorem projection80valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (773+t.val) = true := by decide +kernel
theorem projection80valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (789+t.val) = true := by decide +kernel
theorem projection80valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (805+t.val) = true := by decide +kernel
theorem projection80valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (821+t.val) = true := by decide +kernel
end Smale7.C07
