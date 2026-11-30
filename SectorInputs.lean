/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorHarmonicCoefficients
import GaussAngles
import GaussWeights

noncomputable section
namespace SphericalLogEnergy.Sector
open Real

structure BoundedInput where
  bounds : Archive.Endpoints
  value : ℝ
  mem : bounds.contains value

def quadratureInput (i : Fin 96) (j : Fin 26) : BoundedInput :=
  if j.val = 0 then
    ⟨⟨Gauss.data[i.val]!.nodeLo,Gauss.data[i.val]!.nodeHi⟩,Gauss.node i,Gauss.node_mem i⟩
  else if j.val = 1 then
    ⟨⟨Gauss.data[i.val]!.weightLo,Gauss.data[i.val]!.weightHi⟩,Gauss.weight i,
      (Gauss.weight_mem i).1.le,(Gauss.weight_mem i).2.le⟩
  else if hj : j.val < 14 then
    let k : Fin 12 := ⟨j.val-2,by omega⟩
    let b := Gauss.phaseRows[i.val]!.bounds[k.val]!
    ⟨⟨b.reLo,b.reHi⟩,cos ((k.val+1:ℕ)*(π*Gauss.node i)),
      (Gauss.harmonic_mem i k).1,(Gauss.harmonic_mem i k).2.1⟩
  else
    let k : Fin 12 := ⟨j.val-14,by have := j.isLt; omega⟩
    let b := Gauss.phaseRows[i.val]!.bounds[k.val]!
    ⟨⟨b.imLo,b.imHi⟩,sin ((k.val+1:ℕ)*(π*Gauss.node i)),(Gauss.harmonic_mem i k).2.2⟩

structure CalibrationEnclosures : Prop where
  alpha : Archive.alphaBounds.contains edgePressure
  beta : Archive.betaBounds.contains angleCoefficient
  gamma : Archive.sector_gammaBounds.contains facetCoefficient
  shift : Archive.CBounds.contains coreShift

/-- The actual analytic values in the 2,538 frozen constant slots. The four
calibration enclosures are the remaining scalar input obligations. -/
def archivedInput (h : CalibrationEnclosures) (i : Fin 2538) : BoundedInput :=
  if i.val = 0 then ⟨_,_,h.alpha⟩
  else if i.val = 1 then ⟨_,_,h.beta⟩
  else if i.val = 2 then ⟨_,_,h.gamma⟩
  else if i.val = 3 then ⟨_,_,h.shift⟩
  else if i.val = 4 then ⟨_,_,geometric_constants_enclosed.1⟩
  else if i.val = 5 then ⟨_,_,geometric_constants_enclosed.2.1⟩
  else if i.val = 6 then ⟨_,_,geometric_constants_enclosed.2.2.1⟩
  else if i.val = 7 then ⟨_,_,geometric_constants_enclosed.2.2.2⟩
  else if hcc : i.val < 21 then
    let k : Fin 13 := ⟨i.val-8,by omega⟩
    ⟨_,_,edge_cosine_enclosed k⟩
  else if hsc : i.val < 30 then
    let k : Fin 9 := ⟨i.val-21,by omega⟩
    ⟨_,_,edge_theta_enclosed k⟩
  else if hh : i.val < 42 then
    let k : Fin 12 := ⟨i.val-30,by omega⟩
    ⟨_,_,lattice_harmonics_enclosed k⟩
  else
    let k : Fin 96 := ⟨(i.val-42)/26,by have := i.isLt; omega⟩
    let j : Fin 26 := ⟨(i.val-42)%26,Nat.mod_lt _ (by decide)⟩
    quadratureInput k j

def archivedValue (h : CalibrationEnclosures) (j : ℕ) : ℝ :=
  if hj : j < 2538 then (archivedInput h ⟨j,hj⟩).value else 0

end SphericalLogEnergy.Sector
