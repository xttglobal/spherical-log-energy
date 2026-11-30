/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots44
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection44valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (325+t.val) = true := by decide +kernel
theorem projection44valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (341+t.val) = true := by decide +kernel
theorem projection44valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (357+t.val) = true := by decide +kernel
theorem projection44valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (373+t.val) = true := by decide +kernel
theorem projection44valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (389+t.val) = true := by decide +kernel
theorem projection44valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (405+t.val) = true := by decide +kernel
theorem projection44valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (421+t.val) = true := by decide +kernel
theorem projection44valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (437+t.val) = true := by decide +kernel
end Smale7.C07
