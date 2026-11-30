/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (709+t.val) = true := by decide +kernel
theorem projection7valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (725+t.val) = true := by decide +kernel
theorem projection7valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (741+t.val) = true := by decide +kernel
theorem projection7valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (757+t.val) = true := by decide +kernel
theorem projection7valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (773+t.val) = true := by decide +kernel
theorem projection7valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (789+t.val) = true := by decide +kernel
theorem projection7valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (805+t.val) = true := by decide +kernel
theorem projection7valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (821+t.val) = true := by decide +kernel
end Smale7.C07
