/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots25
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection25valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (325+t.val) = true := by decide +kernel
theorem projection25valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (341+t.val) = true := by decide +kernel
theorem projection25valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (357+t.val) = true := by decide +kernel
theorem projection25valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (373+t.val) = true := by decide +kernel
theorem projection25valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (389+t.val) = true := by decide +kernel
theorem projection25valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (405+t.val) = true := by decide +kernel
theorem projection25valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (421+t.val) = true := by decide +kernel
theorem projection25valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (437+t.val) = true := by decide +kernel
end Smale7.C07
