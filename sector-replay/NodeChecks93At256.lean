/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (325+t.val) = true := by decide +kernel
theorem projection93valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (341+t.val) = true := by decide +kernel
theorem projection93valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (357+t.val) = true := by decide +kernel
theorem projection93valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (373+t.val) = true := by decide +kernel
theorem projection93valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (389+t.val) = true := by decide +kernel
theorem projection93valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (405+t.val) = true := by decide +kernel
theorem projection93valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (421+t.val) = true := by decide +kernel
theorem projection93valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (437+t.val) = true := by decide +kernel
end Smale7.C07
