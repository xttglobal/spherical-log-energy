/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots77
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection77valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (325+t.val) = true := by decide +kernel
theorem projection77valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (341+t.val) = true := by decide +kernel
theorem projection77valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (357+t.val) = true := by decide +kernel
theorem projection77valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (373+t.val) = true := by decide +kernel
theorem projection77valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (389+t.val) = true := by decide +kernel
theorem projection77valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (405+t.val) = true := by decide +kernel
theorem projection77valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (421+t.val) = true := by decide +kernel
theorem projection77valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (437+t.val) = true := by decide +kernel
end Smale7.C07
