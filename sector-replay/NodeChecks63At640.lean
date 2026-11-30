/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (709+t.val) = true := by decide +kernel
theorem projection63valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (725+t.val) = true := by decide +kernel
theorem projection63valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (741+t.val) = true := by decide +kernel
theorem projection63valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (757+t.val) = true := by decide +kernel
theorem projection63valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (773+t.val) = true := by decide +kernel
theorem projection63valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (789+t.val) = true := by decide +kernel
theorem projection63valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (805+t.val) = true := by decide +kernel
theorem projection63valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (821+t.val) = true := by decide +kernel
end Smale7.C07
