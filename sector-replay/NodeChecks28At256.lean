/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots28
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection28valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (325+t.val) = true := by decide +kernel
theorem projection28valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (341+t.val) = true := by decide +kernel
theorem projection28valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (357+t.val) = true := by decide +kernel
theorem projection28valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (373+t.val) = true := by decide +kernel
theorem projection28valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (389+t.val) = true := by decide +kernel
theorem projection28valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (405+t.val) = true := by decide +kernel
theorem projection28valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (421+t.val) = true := by decide +kernel
theorem projection28valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (437+t.val) = true := by decide +kernel
end Smale7.C07
