/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots56
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection56valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (325+t.val) = true := by decide +kernel
theorem projection56valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (341+t.val) = true := by decide +kernel
theorem projection56valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (357+t.val) = true := by decide +kernel
theorem projection56valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (373+t.val) = true := by decide +kernel
theorem projection56valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (389+t.val) = true := by decide +kernel
theorem projection56valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (405+t.val) = true := by decide +kernel
theorem projection56valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (421+t.val) = true := by decide +kernel
theorem projection56valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap56 (437+t.val) = true := by decide +kernel
end Smale7.C07
