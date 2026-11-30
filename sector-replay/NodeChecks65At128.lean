/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (197+t.val) = true := by decide +kernel
theorem projection65valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (213+t.val) = true := by decide +kernel
theorem projection65valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (229+t.val) = true := by decide +kernel
theorem projection65valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (245+t.val) = true := by decide +kernel
theorem projection65valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (261+t.val) = true := by decide +kernel
theorem projection65valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (277+t.val) = true := by decide +kernel
theorem projection65valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (293+t.val) = true := by decide +kernel
theorem projection65valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (309+t.val) = true := by decide +kernel
end Smale7.C07
