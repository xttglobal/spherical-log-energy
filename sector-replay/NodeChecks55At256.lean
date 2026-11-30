/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots55
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection55valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (325+t.val) = true := by decide +kernel
theorem projection55valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (341+t.val) = true := by decide +kernel
theorem projection55valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (357+t.val) = true := by decide +kernel
theorem projection55valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (373+t.val) = true := by decide +kernel
theorem projection55valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (389+t.val) = true := by decide +kernel
theorem projection55valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (405+t.val) = true := by decide +kernel
theorem projection55valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (421+t.val) = true := by decide +kernel
theorem projection55valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (437+t.val) = true := by decide +kernel
end Smale7.C07
