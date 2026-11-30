/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots82
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection82valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (325+t.val) = true := by decide +kernel
theorem projection82valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (341+t.val) = true := by decide +kernel
theorem projection82valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (357+t.val) = true := by decide +kernel
theorem projection82valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (373+t.val) = true := by decide +kernel
theorem projection82valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (389+t.val) = true := by decide +kernel
theorem projection82valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (405+t.val) = true := by decide +kernel
theorem projection82valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (421+t.val) = true := by decide +kernel
theorem projection82valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (437+t.val) = true := by decide +kernel
end Smale7.C07
