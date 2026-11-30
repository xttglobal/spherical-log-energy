/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots88
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection88valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (325+t.val) = true := by decide +kernel
theorem projection88valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (341+t.val) = true := by decide +kernel
theorem projection88valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (357+t.val) = true := by decide +kernel
theorem projection88valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (373+t.val) = true := by decide +kernel
theorem projection88valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (389+t.val) = true := by decide +kernel
theorem projection88valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (405+t.val) = true := by decide +kernel
theorem projection88valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (421+t.val) = true := by decide +kernel
theorem projection88valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (437+t.val) = true := by decide +kernel
end Smale7.C07
