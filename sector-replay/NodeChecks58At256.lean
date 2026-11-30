/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots58
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection58valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (325+t.val) = true := by decide +kernel
theorem projection58valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (341+t.val) = true := by decide +kernel
theorem projection58valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (357+t.val) = true := by decide +kernel
theorem projection58valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (373+t.val) = true := by decide +kernel
theorem projection58valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (389+t.val) = true := by decide +kernel
theorem projection58valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (405+t.val) = true := by decide +kernel
theorem projection58valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (421+t.val) = true := by decide +kernel
theorem projection58valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap58 (437+t.val) = true := by decide +kernel
end Smale7.C07
