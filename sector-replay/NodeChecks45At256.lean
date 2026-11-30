/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots45
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection45valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (325+t.val) = true := by decide +kernel
theorem projection45valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (341+t.val) = true := by decide +kernel
theorem projection45valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (357+t.val) = true := by decide +kernel
theorem projection45valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (373+t.val) = true := by decide +kernel
theorem projection45valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (389+t.val) = true := by decide +kernel
theorem projection45valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (405+t.val) = true := by decide +kernel
theorem projection45valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (421+t.val) = true := by decide +kernel
theorem projection45valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (437+t.val) = true := by decide +kernel
end Smale7.C07
