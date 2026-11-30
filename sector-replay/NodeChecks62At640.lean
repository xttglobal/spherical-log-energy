/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots62
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection62valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (709+t.val) = true := by decide +kernel
theorem projection62valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (725+t.val) = true := by decide +kernel
theorem projection62valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (741+t.val) = true := by decide +kernel
theorem projection62valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (757+t.val) = true := by decide +kernel
theorem projection62valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (773+t.val) = true := by decide +kernel
theorem projection62valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (789+t.val) = true := by decide +kernel
theorem projection62valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (805+t.val) = true := by decide +kernel
theorem projection62valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (821+t.val) = true := by decide +kernel
end Smale7.C07
