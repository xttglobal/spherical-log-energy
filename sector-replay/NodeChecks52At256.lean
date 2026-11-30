/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots52
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection52valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (325+t.val) = true := by decide +kernel
theorem projection52valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (341+t.val) = true := by decide +kernel
theorem projection52valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (357+t.val) = true := by decide +kernel
theorem projection52valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (373+t.val) = true := by decide +kernel
theorem projection52valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (389+t.val) = true := by decide +kernel
theorem projection52valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (405+t.val) = true := by decide +kernel
theorem projection52valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (421+t.val) = true := by decide +kernel
theorem projection52valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap52 (437+t.val) = true := by decide +kernel
end Smale7.C07
