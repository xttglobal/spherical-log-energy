/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1093+t.val) = true := by decide +kernel
theorem projection85valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1109+t.val) = true := by decide +kernel
theorem projection85valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1125+t.val) = true := by decide +kernel
theorem projection85valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1141+t.val) = true := by decide +kernel
theorem projection85valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1157+t.val) = true := by decide +kernel
theorem projection85valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1173+t.val) = true := by decide +kernel
theorem projection85valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1189+t.val) = true := by decide +kernel
theorem projection85valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (1205+t.val) = true := by decide +kernel
end Smale7.C07
