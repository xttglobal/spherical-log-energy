/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots14
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection14valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (709+t.val) = true := by decide +kernel
theorem projection14valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (725+t.val) = true := by decide +kernel
theorem projection14valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (741+t.val) = true := by decide +kernel
theorem projection14valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (757+t.val) = true := by decide +kernel
theorem projection14valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (773+t.val) = true := by decide +kernel
theorem projection14valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (789+t.val) = true := by decide +kernel
theorem projection14valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (805+t.val) = true := by decide +kernel
theorem projection14valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap14 (821+t.val) = true := by decide +kernel
end Smale7.C07
