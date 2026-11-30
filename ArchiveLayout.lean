/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorInputs

namespace SphericalLogEnergy.Sector

/-- Rational endpoints in the order used by the sector instruction input array. -/
def quadratureBounds (n j : ℕ) : Archive.Endpoints :=
  if j = 0 then ⟨Gauss.data[n]!.nodeLo,Gauss.data[n]!.nodeHi⟩
  else if j = 1 then ⟨Gauss.data[n]!.weightLo,Gauss.data[n]!.weightHi⟩
  else if j < 14 then
    let b := Gauss.phaseRows[n]!.bounds[j-2]!
    ⟨b.reLo,b.reHi⟩
  else
    let b := Gauss.phaseRows[n]!.bounds[j-14]!
    ⟨b.imLo,b.imHi⟩

noncomputable def layoutBounds (j : ℕ) : Archive.Endpoints :=
  if j = 0 then Archive.alphaBounds
  else if j = 1 then Archive.betaBounds
  else if j = 2 then Archive.sector_gammaBounds
  else if j = 3 then Archive.CBounds
  else if j = 4 then Archive.piBounds
  else if j = 5 then Archive.d2Bounds
  else if j = 6 then Archive.r2Bounds
  else if j = 7 then Archive.sigma2Bounds
  else if j < 21 then Archive.ccBounds[j-8]!
  else if j < 30 then Archive.scBounds[j-21]!
  else if j < 42 then Archive.harmonicBounds[j-30]!
  else quadratureBounds ((j-42)/26) ((j-42)%26)

theorem quadratureInput_bounds (n : Fin 96) (j : Fin 26) :
    (quadratureInput n j).bounds = quadratureBounds n j := by
  unfold quadratureInput quadratureBounds
  split_ifs <;> rfl

theorem archivedInput_bounds (h : CalibrationEnclosures) (i : Fin 2538) :
    (archivedInput h i).bounds = layoutBounds i := by
  unfold archivedInput layoutBounds
  by_cases h0 : i.val = 0
  · rw [if_pos h0,if_pos h0]
  rw [if_neg h0,if_neg h0]
  by_cases h1 : i.val = 1
  · rw [if_pos h1,if_pos h1]
  rw [if_neg h1,if_neg h1]
  by_cases h2 : i.val = 2
  · rw [if_pos h2,if_pos h2]
  rw [if_neg h2,if_neg h2]
  by_cases h3 : i.val = 3
  · rw [if_pos h3,if_pos h3]
  rw [if_neg h3,if_neg h3]
  by_cases h4 : i.val = 4
  · rw [if_pos h4,if_pos h4]
  rw [if_neg h4,if_neg h4]
  by_cases h5 : i.val = 5
  · rw [if_pos h5,if_pos h5]
  rw [if_neg h5,if_neg h5]
  by_cases h6 : i.val = 6
  · rw [if_pos h6,if_pos h6]
  rw [if_neg h6,if_neg h6]
  by_cases h7 : i.val = 7
  · rw [if_pos h7,if_pos h7]
  rw [if_neg h7,if_neg h7]
  by_cases h8 : i.val < 21
  · rw [dif_pos h8,if_pos h8]
  rw [dif_neg h8,if_neg h8]
  by_cases h9 : i.val < 30
  · rw [dif_pos h9,if_pos h9]
  rw [dif_neg h9,if_neg h9]
  by_cases h10 : i.val < 42
  · rw [dif_pos h10,if_pos h10]
  rw [dif_neg h10,if_neg h10]
  exact quadratureInput_bounds _ _

theorem layout_contains (h : CalibrationEnclosures) {j : ℕ} (hj : j < 2538) :
    (layoutBounds j).contains (archivedValue h j) := by
  rw [archivedValue,dif_pos hj,← archivedInput_bounds h ⟨j,hj⟩]
  exact (archivedInput h ⟨j,hj⟩).mem

end SphericalLogEnergy.Sector
