/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeHom

noncomputable section
namespace SphericalLogEnergy.Sector

def realArithmetic : NodeArithmetic ℝ :=
  ⟨Nat.cast,-1,(·+·),Neg.neg,(·*·),Inv.inv,Real.sin,Real.cos,Real.log⟩

end SphericalLogEnergy.Sector
