/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots11
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection11valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (325+t.val) = true := by decide +kernel
theorem projection11valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (341+t.val) = true := by decide +kernel
theorem projection11valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (357+t.val) = true := by decide +kernel
theorem projection11valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (373+t.val) = true := by decide +kernel
theorem projection11valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (389+t.val) = true := by decide +kernel
theorem projection11valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (405+t.val) = true := by decide +kernel
theorem projection11valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (421+t.val) = true := by decide +kernel
theorem projection11valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (437+t.val) = true := by decide +kernel
end Smale7.C07
