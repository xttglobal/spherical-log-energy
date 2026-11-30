/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots33
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection33valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (325+t.val) = true := by decide +kernel
theorem projection33valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (341+t.val) = true := by decide +kernel
theorem projection33valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (357+t.val) = true := by decide +kernel
theorem projection33valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (373+t.val) = true := by decide +kernel
theorem projection33valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (389+t.val) = true := by decide +kernel
theorem projection33valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (405+t.val) = true := by decide +kernel
theorem projection33valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (421+t.val) = true := by decide +kernel
theorem projection33valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (437+t.val) = true := by decide +kernel
end Smale7.C07
