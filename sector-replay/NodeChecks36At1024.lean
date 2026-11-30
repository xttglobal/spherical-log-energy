/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots36
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection36valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1093+t.val) = true := by decide +kernel
theorem projection36valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1109+t.val) = true := by decide +kernel
theorem projection36valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1125+t.val) = true := by decide +kernel
theorem projection36valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1141+t.val) = true := by decide +kernel
theorem projection36valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1157+t.val) = true := by decide +kernel
theorem projection36valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1173+t.val) = true := by decide +kernel
theorem projection36valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1189+t.val) = true := by decide +kernel
theorem projection36valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap36 (1205+t.val) = true := by decide +kernel
end Smale7.C07
