/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots35
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection35valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (325+t.val) = true := by decide +kernel
theorem projection35valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (341+t.val) = true := by decide +kernel
theorem projection35valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (357+t.val) = true := by decide +kernel
theorem projection35valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (373+t.val) = true := by decide +kernel
theorem projection35valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (389+t.val) = true := by decide +kernel
theorem projection35valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (405+t.val) = true := by decide +kernel
theorem projection35valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (421+t.val) = true := by decide +kernel
theorem projection35valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (437+t.val) = true := by decide +kernel
end Smale7.C07
