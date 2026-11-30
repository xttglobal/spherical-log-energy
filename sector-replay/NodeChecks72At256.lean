/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots72
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection72valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (325+t.val) = true := by decide +kernel
theorem projection72valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (341+t.val) = true := by decide +kernel
theorem projection72valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (357+t.val) = true := by decide +kernel
theorem projection72valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (373+t.val) = true := by decide +kernel
theorem projection72valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (389+t.val) = true := by decide +kernel
theorem projection72valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (405+t.val) = true := by decide +kernel
theorem projection72valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (421+t.val) = true := by decide +kernel
theorem projection72valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (437+t.val) = true := by decide +kernel
end Smale7.C07
