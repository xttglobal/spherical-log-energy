/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots60
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection60valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (325+t.val) = true := by decide +kernel
theorem projection60valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (341+t.val) = true := by decide +kernel
theorem projection60valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (357+t.val) = true := by decide +kernel
theorem projection60valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (373+t.val) = true := by decide +kernel
theorem projection60valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (389+t.val) = true := by decide +kernel
theorem projection60valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (405+t.val) = true := by decide +kernel
theorem projection60valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (421+t.val) = true := by decide +kernel
theorem projection60valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap60 (437+t.val) = true := by decide +kernel
end Smale7.C07
