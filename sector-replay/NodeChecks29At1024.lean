/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots29
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection29valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1093+t.val) = true := by decide +kernel
theorem projection29valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1109+t.val) = true := by decide +kernel
theorem projection29valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1125+t.val) = true := by decide +kernel
theorem projection29valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1141+t.val) = true := by decide +kernel
theorem projection29valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1157+t.val) = true := by decide +kernel
theorem projection29valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1173+t.val) = true := by decide +kernel
theorem projection29valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1189+t.val) = true := by decide +kernel
theorem projection29valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (1205+t.val) = true := by decide +kernel
end Smale7.C07
