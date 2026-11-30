/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (325+t.val) = true := by decide +kernel
theorem projection85valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (341+t.val) = true := by decide +kernel
theorem projection85valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (357+t.val) = true := by decide +kernel
theorem projection85valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (373+t.val) = true := by decide +kernel
theorem projection85valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (389+t.val) = true := by decide +kernel
theorem projection85valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (405+t.val) = true := by decide +kernel
theorem projection85valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (421+t.val) = true := by decide +kernel
theorem projection85valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (437+t.val) = true := by decide +kernel
end Smale7.C07
