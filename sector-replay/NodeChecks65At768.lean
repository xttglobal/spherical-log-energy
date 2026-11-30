/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (837+t.val) = true := by decide +kernel
theorem projection65valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (853+t.val) = true := by decide +kernel
theorem projection65valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (869+t.val) = true := by decide +kernel
theorem projection65valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (885+t.val) = true := by decide +kernel
theorem projection65valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (901+t.val) = true := by decide +kernel
theorem projection65valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (917+t.val) = true := by decide +kernel
theorem projection65valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (933+t.val) = true := by decide +kernel
theorem projection65valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (949+t.val) = true := by decide +kernel
end Smale7.C07
