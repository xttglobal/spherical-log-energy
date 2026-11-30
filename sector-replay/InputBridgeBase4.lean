/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgeBase3
noncomputable section
namespace SphericalLogEnergy.Sector
open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07
theorem archivedValue_mem (h : CalibrationEnclosures) {j : ℕ} (hj : j < 2538) :
    archivedValue h j ∈ inputBox j := by
  have hm := layout_contains h hj
  exact mem_rational_box (lo:=(layoutBounds j).lo) (hi:=(layoutBounds j).hi) hm.1 hm.2

end SphericalLogEnergy.Sector
