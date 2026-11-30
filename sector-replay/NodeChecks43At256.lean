/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots43
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection43valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (325+t.val) = true := by decide +kernel
theorem projection43valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (341+t.val) = true := by decide +kernel
theorem projection43valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (357+t.val) = true := by decide +kernel
theorem projection43valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (373+t.val) = true := by decide +kernel
theorem projection43valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (389+t.val) = true := by decide +kernel
theorem projection43valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (405+t.val) = true := by decide +kernel
theorem projection43valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (421+t.val) = true := by decide +kernel
theorem projection43valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap43 (437+t.val) = true := by decide +kernel
end Smale7.C07
