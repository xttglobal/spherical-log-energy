/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchiveLayout
import SectorNode

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset

/-- Full-program input register for a local slot of the reindexed quadrature circuit. -/
def fullSlot (i : Fin 96) (j : ℕ) := if j<5 then j else if j<9 then j+1 else if j<43 then j+2 else j+2+26*i.val

def localPhysical (h : CalibrationEnclosures) (i : Fin 96) (x : Fin 3 → ℝ) (j : ℕ) :=
  if hj : j<3 then x ⟨j,hj⟩ else archivedValue h (fullSlot i j-3)

theorem archived_quadrature (h : CalibrationEnclosures) (i : Fin 96) (u : Fin 26) :
    archivedValue h (42+26*i.val+u.val) = (quadratureInput i u).value := by
  let t := 42+26*i.val+u.val
  have hi := i.isLt
  have hu := u.isLt
  have Hk : (t-42)/26=i.val := by dsimp [t]; omega
  have Hu : (t-42)%26=u.val := by dsimp [t]; omega
  change archivedValue h t = _
  rw [archivedValue,dif_pos (show t<2538 by dsimp [t]; omega)]
  unfold archivedInput
  simp only [if_neg (show ¬t=0 by dsimp [t]; omega),
    if_neg (show ¬t=1 by dsimp [t]; omega),
    if_neg (show ¬t=2 by dsimp [t]; omega),
    if_neg (show ¬t=3 by dsimp [t]; omega),
    if_neg (show ¬t=4 by dsimp [t]; omega),
    if_neg (show ¬t=5 by dsimp [t]; omega),
    if_neg (show ¬t=6 by dsimp [t]; omega),
    if_neg (show ¬t=7 by dsimp [t]; omega),
    dif_neg (show ¬t<21 by dsimp [t]; omega),
    dif_neg (show ¬t<30 by dsimp [t]; omega),
    dif_neg (show ¬t<42 by dsimp [t]; omega)]
  congr 2 <;> apply Fin.ext <;> assumption

theorem archived_cc (h : CalibrationEnclosures) (k : Fin 13) :
    archivedValue h (8+k.val) = cosinePolynomial.coeff k.val := by
  have hk := k.isLt
  rw [cosinePolynomial_coeff,if_pos hk]
  unfold archivedValue
  rw [dif_pos (show 8+k.val < 2538 by omega)]
  unfold archivedInput
  simp only [if_neg (show ¬8+k.val=0 by omega),
    if_neg (show ¬8+k.val=1 by omega),
    if_neg (show ¬8+k.val=2 by omega),
    if_neg (show ¬8+k.val=3 by omega),
    if_neg (show ¬8+k.val=4 by omega),
    if_neg (show ¬8+k.val=5 by omega),
    if_neg (show ¬8+k.val=6 by omega),
    if_neg (show ¬8+k.val=7 by omega),
    dif_pos (show 8+k.val<21 by omega),Nat.add_sub_cancel_left]

theorem archived_sc (h : CalibrationEnclosures) (k : Fin 9) :
    archivedValue h (21+k.val) = thetaPolynomial.coeff k.val := by
  have hk := k.isLt
  unfold archivedValue
  rw [dif_pos (show 21+k.val < 2538 by omega)]
  unfold archivedInput
  simp only [if_neg (show ¬21+k.val=0 by omega),
    if_neg (show ¬21+k.val=1 by omega),
    if_neg (show ¬21+k.val=2 by omega),
    if_neg (show ¬21+k.val=3 by omega),
    if_neg (show ¬21+k.val=4 by omega),
    if_neg (show ¬21+k.val=5 by omega),
    if_neg (show ¬21+k.val=6 by omega),
    if_neg (show ¬21+k.val=7 by omega),
    dif_neg (show ¬21+k.val<21 by omega),
    dif_pos (show 21+k.val<30 by omega),Nat.add_sub_cancel_left]

theorem archived_harmonic (h : CalibrationEnclosures) (k : Fin 12) :
    archivedValue h (30+k.val) = latticeModel.harmonic k := by
  have hk := k.isLt
  unfold archivedValue
  rw [dif_pos (show 30+k.val < 2538 by omega)]
  unfold archivedInput
  simp only [if_neg (show ¬30+k.val=0 by omega),
    if_neg (show ¬30+k.val=1 by omega),
    if_neg (show ¬30+k.val=2 by omega),
    if_neg (show ¬30+k.val=3 by omega),
    if_neg (show ¬30+k.val=4 by omega),
    if_neg (show ¬30+k.val=5 by omega),
    if_neg (show ¬30+k.val=6 by omega),
    if_neg (show ¬30+k.val=7 by omega),
    dif_neg (show ¬30+k.val<21 by omega),
    dif_neg (show ¬30+k.val<30 by omega),
    dif_pos (show 30+k.val<42 by omega),Nat.add_sub_cancel_left]
  rfl

theorem localPhysical_quadrature (h : CalibrationEnclosures) (i : Fin 96) (x : Fin 3 → ℝ) (u : Fin 26) :
    localPhysical h i x (43+u.val) = (quadratureInput i u).value := by
  unfold localPhysical fullSlot
  simp only [dif_neg (show ¬43+u.val<3 by omega),if_neg (show ¬43+u.val<5 by omega),
    if_neg (show ¬43+u.val<9 by omega),if_neg (show ¬43+u.val<43 by omega)]
  rw [show 43+u.val+2+26*i.val-3 = 42+26*i.val+u.val by omega]
  exact archived_quadrature h i u

theorem localPhysical_sample (h : CalibrationEnclosures) (i : Fin 96) (x : Fin 3 → ℝ) :
    localPhysical h i x 43 = (physicalSample i).x ∧
      localPhysical h i x 44 = (physicalSample i).weight ∧
      (∀ k : Fin 12, localPhysical h i x (45+k.val) = (physicalSample i).cosines k) ∧
      (∀ k : Fin 12, localPhysical h i x (57+k.val) = (physicalSample i).sines k) := by
  refine ⟨localPhysical_quadrature h i x 0,localPhysical_quadrature h i x 1,?_,?_⟩
  · intro k
    have hk := k.isLt
    have H := localPhysical_quadrature h i x (⟨2+k.val,by omega⟩ : Fin 26)
    simp only [quadratureInput,if_neg (show ¬2+k.val=0 by omega),
      if_neg (show ¬2+k.val=1 by omega),dif_pos (show 2+k.val<14 by omega),
      Nat.add_sub_cancel_left] at H
    exact (show 43+(2+k.val)=45+k.val by omega) ▸ H
  · intro k
    have hk := k.isLt
    have H := localPhysical_quadrature h i x (⟨14+k.val,by omega⟩ : Fin 26)
    simp only [quadratureInput,if_neg (show ¬14+k.val=0 by omega),
      if_neg (show ¬14+k.val=1 by omega),dif_neg (show ¬14+k.val<14 by omega),
      Nat.add_sub_cancel_left] at H
    exact (show 43+(14+k.val)=57+k.val by omega) ▸ H

end SphericalLogEnergy.Sector
