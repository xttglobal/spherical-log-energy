/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (709+t.val) = true := by decide +kernel
theorem projection40valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (725+t.val) = true := by decide +kernel
theorem projection40valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (741+t.val) = true := by decide +kernel
theorem projection40valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (757+t.val) = true := by decide +kernel
theorem projection40valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (773+t.val) = true := by decide +kernel
theorem projection40valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (789+t.val) = true := by decide +kernel
theorem projection40valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (805+t.val) = true := by decide +kernel
theorem projection40valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (821+t.val) = true := by decide +kernel
end Smale7.C07
