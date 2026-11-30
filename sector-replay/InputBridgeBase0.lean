/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchiveLayout
import Smale7.ArchivedInputMembership

noncomputable section
namespace SphericalLogEnergy.Sector
open LeanCert.Core LeanCert.Engine Smale7 Smale7.C07

theorem arrayEnv_ofFn_append {n : Nat} (f : Fin n → IntervalDyadic)
    (tail : Array IntervalDyadic) (i : Nat) :
    arrayEnv (Array.ofFn f ++ tail) i =
      if h : i < n then f ⟨i,h⟩ else arrayEnv tail (i-n) := by
  exact Smale7.C07.arrayEnv_ofFn_append f tail i

end SphericalLogEnergy.Sector
