/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (709+t.val) = true := by decide +kernel
theorem projection60valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (725+t.val) = true := by decide +kernel
theorem projection60valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (741+t.val) = true := by decide +kernel
theorem projection60valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (757+t.val) = true := by decide +kernel
theorem projection60valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (773+t.val) = true := by decide +kernel
theorem projection60valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (789+t.val) = true := by decide +kernel
theorem projection60valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (805+t.val) = true := by decide +kernel
theorem projection60valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (821+t.val) = true := by decide +kernel
end Smale7.C07
