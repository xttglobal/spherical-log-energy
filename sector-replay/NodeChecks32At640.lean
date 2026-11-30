/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots32
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection32valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (709+t.val) = true := by decide +kernel
theorem projection32valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (725+t.val) = true := by decide +kernel
theorem projection32valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (741+t.val) = true := by decide +kernel
theorem projection32valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (757+t.val) = true := by decide +kernel
theorem projection32valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (773+t.val) = true := by decide +kernel
theorem projection32valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (789+t.val) = true := by decide +kernel
theorem projection32valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (805+t.val) = true := by decide +kernel
theorem projection32valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (821+t.val) = true := by decide +kernel
end Smale7.C07
