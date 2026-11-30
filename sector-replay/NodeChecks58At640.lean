/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots58
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection58valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (709+t.val) = true := by decide +kernel
theorem projection58valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (725+t.val) = true := by decide +kernel
theorem projection58valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (741+t.val) = true := by decide +kernel
theorem projection58valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (757+t.val) = true := by decide +kernel
theorem projection58valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (773+t.val) = true := by decide +kernel
theorem projection58valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (789+t.val) = true := by decide +kernel
theorem projection58valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (805+t.val) = true := by decide +kernel
theorem projection58valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (821+t.val) = true := by decide +kernel
end Smale7.C07
