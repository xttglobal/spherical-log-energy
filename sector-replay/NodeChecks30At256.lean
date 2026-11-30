/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (325+t.val) = true := by decide +kernel
theorem projection30valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (341+t.val) = true := by decide +kernel
theorem projection30valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (357+t.val) = true := by decide +kernel
theorem projection30valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (373+t.val) = true := by decide +kernel
theorem projection30valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (389+t.val) = true := by decide +kernel
theorem projection30valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (405+t.val) = true := by decide +kernel
theorem projection30valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (421+t.val) = true := by decide +kernel
theorem projection30valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (437+t.val) = true := by decide +kernel
end Smale7.C07
