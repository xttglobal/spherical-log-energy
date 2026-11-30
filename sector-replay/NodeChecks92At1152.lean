/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots92
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection92valid1152 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (1221+t.val) = true := by decide +kernel
theorem projection92valid1168 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (1237+t.val) = true := by decide +kernel
theorem projection92valid1184 : ∀ t : Fin 5, projectionCheck weightedLookup sectorLookup nodeMap92 (1253+t.val) = true := by decide +kernel
end Smale7.C07
