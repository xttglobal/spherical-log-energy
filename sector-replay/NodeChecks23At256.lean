/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots23
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection23valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (325+t.val) = true := by decide +kernel
theorem projection23valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (341+t.val) = true := by decide +kernel
theorem projection23valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (357+t.val) = true := by decide +kernel
theorem projection23valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (373+t.val) = true := by decide +kernel
theorem projection23valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (389+t.val) = true := by decide +kernel
theorem projection23valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (405+t.val) = true := by decide +kernel
theorem projection23valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (421+t.val) = true := by decide +kernel
theorem projection23valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (437+t.val) = true := by decide +kernel
end Smale7.C07
