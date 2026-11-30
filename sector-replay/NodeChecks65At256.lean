/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (325+t.val) = true := by decide +kernel
theorem projection65valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (341+t.val) = true := by decide +kernel
theorem projection65valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (357+t.val) = true := by decide +kernel
theorem projection65valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (373+t.val) = true := by decide +kernel
theorem projection65valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (389+t.val) = true := by decide +kernel
theorem projection65valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (405+t.val) = true := by decide +kernel
theorem projection65valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (421+t.val) = true := by decide +kernel
theorem projection65valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (437+t.val) = true := by decide +kernel
end Smale7.C07
