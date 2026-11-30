/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots75
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection75valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1093+t.val) = true := by decide +kernel
theorem projection75valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1109+t.val) = true := by decide +kernel
theorem projection75valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1125+t.val) = true := by decide +kernel
theorem projection75valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1141+t.val) = true := by decide +kernel
theorem projection75valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1157+t.val) = true := by decide +kernel
theorem projection75valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1173+t.val) = true := by decide +kernel
theorem projection75valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1189+t.val) = true := by decide +kernel
theorem projection75valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (1205+t.val) = true := by decide +kernel
end Smale7.C07
