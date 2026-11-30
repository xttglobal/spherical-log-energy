/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots34
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection34valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (325+t.val) = true := by decide +kernel
theorem projection34valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (341+t.val) = true := by decide +kernel
theorem projection34valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (357+t.val) = true := by decide +kernel
theorem projection34valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (373+t.val) = true := by decide +kernel
theorem projection34valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (389+t.val) = true := by decide +kernel
theorem projection34valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (405+t.val) = true := by decide +kernel
theorem projection34valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (421+t.val) = true := by decide +kernel
theorem projection34valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap34 (437+t.val) = true := by decide +kernel
end Smale7.C07
