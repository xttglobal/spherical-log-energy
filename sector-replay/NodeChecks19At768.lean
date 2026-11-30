/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots19
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection19valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (837+t.val) = true := by decide +kernel
theorem projection19valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (853+t.val) = true := by decide +kernel
theorem projection19valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (869+t.val) = true := by decide +kernel
theorem projection19valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (885+t.val) = true := by decide +kernel
theorem projection19valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (901+t.val) = true := by decide +kernel
theorem projection19valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (917+t.val) = true := by decide +kernel
theorem projection19valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (933+t.val) = true := by decide +kernel
theorem projection19valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (949+t.val) = true := by decide +kernel
end Smale7.C07
