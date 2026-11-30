/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots90
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection90valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (709+t.val) = true := by decide +kernel
theorem projection90valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (725+t.val) = true := by decide +kernel
theorem projection90valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (741+t.val) = true := by decide +kernel
theorem projection90valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (757+t.val) = true := by decide +kernel
theorem projection90valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (773+t.val) = true := by decide +kernel
theorem projection90valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (789+t.val) = true := by decide +kernel
theorem projection90valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (805+t.val) = true := by decide +kernel
theorem projection90valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap90 (821+t.val) = true := by decide +kernel
end Smale7.C07
