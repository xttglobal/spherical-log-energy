/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots62
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection62valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (325+t.val) = true := by decide +kernel
theorem projection62valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (341+t.val) = true := by decide +kernel
theorem projection62valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (357+t.val) = true := by decide +kernel
theorem projection62valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (373+t.val) = true := by decide +kernel
theorem projection62valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (389+t.val) = true := by decide +kernel
theorem projection62valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (405+t.val) = true := by decide +kernel
theorem projection62valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (421+t.val) = true := by decide +kernel
theorem projection62valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap62 (437+t.val) = true := by decide +kernel
end Smale7.C07
