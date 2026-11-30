/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots66
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection66valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (325+t.val) = true := by decide +kernel
theorem projection66valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (341+t.val) = true := by decide +kernel
theorem projection66valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (357+t.val) = true := by decide +kernel
theorem projection66valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (373+t.val) = true := by decide +kernel
theorem projection66valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (389+t.val) = true := by decide +kernel
theorem projection66valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (405+t.val) = true := by decide +kernel
theorem projection66valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (421+t.val) = true := by decide +kernel
theorem projection66valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (437+t.val) = true := by decide +kernel
end Smale7.C07
