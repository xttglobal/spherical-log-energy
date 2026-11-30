/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots89
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection89valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (325+t.val) = true := by decide +kernel
theorem projection89valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (341+t.val) = true := by decide +kernel
theorem projection89valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (357+t.val) = true := by decide +kernel
theorem projection89valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (373+t.val) = true := by decide +kernel
theorem projection89valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (389+t.val) = true := by decide +kernel
theorem projection89valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (405+t.val) = true := by decide +kernel
theorem projection89valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (421+t.val) = true := by decide +kernel
theorem projection89valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (437+t.val) = true := by decide +kernel
end Smale7.C07
