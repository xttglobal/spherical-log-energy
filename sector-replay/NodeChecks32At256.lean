/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots32
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection32valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (325+t.val) = true := by decide +kernel
theorem projection32valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (341+t.val) = true := by decide +kernel
theorem projection32valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (357+t.val) = true := by decide +kernel
theorem projection32valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (373+t.val) = true := by decide +kernel
theorem projection32valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (389+t.val) = true := by decide +kernel
theorem projection32valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (405+t.val) = true := by decide +kernel
theorem projection32valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (421+t.val) = true := by decide +kernel
theorem projection32valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap32 (437+t.val) = true := by decide +kernel
end Smale7.C07
