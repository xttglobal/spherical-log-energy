/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1093+t.val) = true := by decide +kernel
theorem projection63valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1109+t.val) = true := by decide +kernel
theorem projection63valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1125+t.val) = true := by decide +kernel
theorem projection63valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1141+t.val) = true := by decide +kernel
theorem projection63valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1157+t.val) = true := by decide +kernel
theorem projection63valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1173+t.val) = true := by decide +kernel
theorem projection63valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1189+t.val) = true := by decide +kernel
theorem projection63valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (1205+t.val) = true := by decide +kernel
end Smale7.C07
