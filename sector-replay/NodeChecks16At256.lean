/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots16
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection16valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (325+t.val) = true := by decide +kernel
theorem projection16valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (341+t.val) = true := by decide +kernel
theorem projection16valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (357+t.val) = true := by decide +kernel
theorem projection16valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (373+t.val) = true := by decide +kernel
theorem projection16valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (389+t.val) = true := by decide +kernel
theorem projection16valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (405+t.val) = true := by decide +kernel
theorem projection16valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (421+t.val) = true := by decide +kernel
theorem projection16valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (437+t.val) = true := by decide +kernel
end Smale7.C07
