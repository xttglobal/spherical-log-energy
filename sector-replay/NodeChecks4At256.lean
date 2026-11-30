/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots4
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection4valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (325+t.val) = true := by decide +kernel
theorem projection4valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (341+t.val) = true := by decide +kernel
theorem projection4valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (357+t.val) = true := by decide +kernel
theorem projection4valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (373+t.val) = true := by decide +kernel
theorem projection4valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (389+t.val) = true := by decide +kernel
theorem projection4valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (405+t.val) = true := by decide +kernel
theorem projection4valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (421+t.val) = true := by decide +kernel
theorem projection4valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (437+t.val) = true := by decide +kernel
end Smale7.C07
