/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (325+t.val) = true := by decide +kernel
theorem projection80valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (341+t.val) = true := by decide +kernel
theorem projection80valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (357+t.val) = true := by decide +kernel
theorem projection80valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (373+t.val) = true := by decide +kernel
theorem projection80valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (389+t.val) = true := by decide +kernel
theorem projection80valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (405+t.val) = true := by decide +kernel
theorem projection80valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (421+t.val) = true := by decide +kernel
theorem projection80valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (437+t.val) = true := by decide +kernel
end Smale7.C07
