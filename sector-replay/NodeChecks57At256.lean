/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots57
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection57valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (325+t.val) = true := by decide +kernel
theorem projection57valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (341+t.val) = true := by decide +kernel
theorem projection57valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (357+t.val) = true := by decide +kernel
theorem projection57valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (373+t.val) = true := by decide +kernel
theorem projection57valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (389+t.val) = true := by decide +kernel
theorem projection57valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (405+t.val) = true := by decide +kernel
theorem projection57valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (421+t.val) = true := by decide +kernel
theorem projection57valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap57 (437+t.val) = true := by decide +kernel
end Smale7.C07
