/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots61
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection61valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (325+t.val) = true := by decide +kernel
theorem projection61valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (341+t.val) = true := by decide +kernel
theorem projection61valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (357+t.val) = true := by decide +kernel
theorem projection61valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (373+t.val) = true := by decide +kernel
theorem projection61valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (389+t.val) = true := by decide +kernel
theorem projection61valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (405+t.val) = true := by decide +kernel
theorem projection61valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (421+t.val) = true := by decide +kernel
theorem projection61valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap61 (437+t.val) = true := by decide +kernel
end Smale7.C07
