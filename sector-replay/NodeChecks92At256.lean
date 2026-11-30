/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots92
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection92valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (325+t.val) = true := by decide +kernel
theorem projection92valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (341+t.val) = true := by decide +kernel
theorem projection92valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (357+t.val) = true := by decide +kernel
theorem projection92valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (373+t.val) = true := by decide +kernel
theorem projection92valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (389+t.val) = true := by decide +kernel
theorem projection92valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (405+t.val) = true := by decide +kernel
theorem projection92valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (421+t.val) = true := by decide +kernel
theorem projection92valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (437+t.val) = true := by decide +kernel
end Smale7.C07
