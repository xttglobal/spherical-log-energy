/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots49
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection49valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (325+t.val) = true := by decide +kernel
theorem projection49valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (341+t.val) = true := by decide +kernel
theorem projection49valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (357+t.val) = true := by decide +kernel
theorem projection49valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (373+t.val) = true := by decide +kernel
theorem projection49valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (389+t.val) = true := by decide +kernel
theorem projection49valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (405+t.val) = true := by decide +kernel
theorem projection49valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (421+t.val) = true := by decide +kernel
theorem projection49valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap49 (437+t.val) = true := by decide +kernel
end Smale7.C07
