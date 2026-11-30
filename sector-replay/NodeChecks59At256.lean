/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots59
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection59valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (325+t.val) = true := by decide +kernel
theorem projection59valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (341+t.val) = true := by decide +kernel
theorem projection59valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (357+t.val) = true := by decide +kernel
theorem projection59valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (373+t.val) = true := by decide +kernel
theorem projection59valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (389+t.val) = true := by decide +kernel
theorem projection59valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (405+t.val) = true := by decide +kernel
theorem projection59valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (421+t.val) = true := by decide +kernel
theorem projection59valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap59 (437+t.val) = true := by decide +kernel
end Smale7.C07
