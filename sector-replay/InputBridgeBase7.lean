/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgeBase6
noncomputable section
namespace SphericalLogEnergy.Sector
open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07
theorem prependInputBlock (h : CalibrationEnclosures) {start size : ℕ}
    (a tail : Array IntervalDyadic)
    (hlt : start+size ≤ 2538)
    (he : a = Array.ofFn (fun i : Fin size => inputBox (start+i.val)))
    (ht : validSuffix h (start+size) tail) : validSuffix h start (a++tail) := by
  intro j
  rw [he,arrayEnv_ofFn_append]
  split
  next hj => exact archivedValue_mem h (j:=start+j) (by omega)
  next hj =>
    have e : start+size+(j-size) = start+j := by omega
    simpa only [e] using ht (j-size)

end SphericalLogEnergy.Sector
