/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots76
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection76valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (325+t.val) = true := by decide +kernel
theorem projection76valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (341+t.val) = true := by decide +kernel
theorem projection76valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (357+t.val) = true := by decide +kernel
theorem projection76valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (373+t.val) = true := by decide +kernel
theorem projection76valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (389+t.val) = true := by decide +kernel
theorem projection76valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (405+t.val) = true := by decide +kernel
theorem projection76valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (421+t.val) = true := by decide +kernel
theorem projection76valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (437+t.val) = true := by decide +kernel
end Smale7.C07
