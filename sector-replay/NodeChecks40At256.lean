/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots40
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection40valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (325+t.val) = true := by decide +kernel
theorem projection40valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (341+t.val) = true := by decide +kernel
theorem projection40valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (357+t.val) = true := by decide +kernel
theorem projection40valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (373+t.val) = true := by decide +kernel
theorem projection40valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (389+t.val) = true := by decide +kernel
theorem projection40valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (405+t.val) = true := by decide +kernel
theorem projection40valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (421+t.val) = true := by decide +kernel
theorem projection40valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap40 (437+t.val) = true := by decide +kernel
end Smale7.C07
