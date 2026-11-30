/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots78
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection78valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (325+t.val) = true := by decide +kernel
theorem projection78valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (341+t.val) = true := by decide +kernel
theorem projection78valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (357+t.val) = true := by decide +kernel
theorem projection78valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (373+t.val) = true := by decide +kernel
theorem projection78valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (389+t.val) = true := by decide +kernel
theorem projection78valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (405+t.val) = true := by decide +kernel
theorem projection78valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (421+t.val) = true := by decide +kernel
theorem projection78valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap78 (437+t.val) = true := by decide +kernel
end Smale7.C07
