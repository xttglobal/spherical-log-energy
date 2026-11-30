/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots72
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection72valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (837+t.val) = true := by decide +kernel
theorem projection72valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (853+t.val) = true := by decide +kernel
theorem projection72valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (869+t.val) = true := by decide +kernel
theorem projection72valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (885+t.val) = true := by decide +kernel
theorem projection72valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (901+t.val) = true := by decide +kernel
theorem projection72valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (917+t.val) = true := by decide +kernel
theorem projection72valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (933+t.val) = true := by decide +kernel
theorem projection72valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (949+t.val) = true := by decide +kernel
end Smale7.C07
