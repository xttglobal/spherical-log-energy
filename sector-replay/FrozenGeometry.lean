/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialBatch
import RadialModel

namespace Smale7.Fast.Profile
open LeanCert.Core SphericalLogEnergy SphericalLogEnergy.Sector PhysicalCells Real

def boxD (b : Box) : IntervalRat := ordered b.dl b.dh
def boxM (b : Box) : IntervalRat := ordered b.ml b.mh
def boxW (b : Box) : IntervalRat := ordered b.wl b.wh

def physicalWeight (i : Fin 96) : IntervalRat :=
  ordered (Gauss.data[i.val]!).weightLo (Gauss.data[i.val]!).weightHi

theorem physicalWeight_mem (i : Fin 96) : Gauss.weight i ∈ physicalWeight i :=
  ordered_mem (Gauss.weight_mem i).1.le (Gauss.weight_mem i).2.le

def widthScale : IntervalRat := (archiveBox Archive.sigma2Bounds).scale 6
def energyScale : IntervalRat := (archiveBox Archive.sigma2Bounds).scale (1/8)
def actionShift : IntervalRat := archiveBox Archive.sector_gammaBounds

theorem widthScale_mem : 6/π ∈ widthScale := by
  simpa [widthScale,div_eq_mul_inv,one_mul] using
    IntervalRat.mem_scale 6 (mem_archiveBox geometric_constants_enclosed.2.2.2)

theorem energyScale_mem : (8*π)⁻¹ ∈ energyScale := by
  have h := IntervalRat.mem_scale (1/8) (mem_archiveBox geometric_constants_enclosed.2.2.2)
  have e : (8*π)⁻¹ = (((1/8:ℚ):ℝ)*(1/π)) := by push_cast; ring
  rw [e]
  exact h

theorem actionShift_mem : latticeModel.gamma ∈ actionShift :=
  mem_archiveBox physicalCalibrationEnclosures.gamma

def angleInterval (b : Box) (i : Fin 96) : IntervalRat :=
  roundBox ((boxM b).add ((boxW b).mul (actualNode i)))

def cosInterval (b : Box) (i : Fin 96) : IntervalRat :=
  roundBox (Smale7.cosEndpoints (angleInterval b i) 10)

def geometryGuard (b : Box) (i : Fin 96) : Bool :=
  decide (0 < (boxD b).lo ∧ 0 < (cosInterval b i).lo)

def radiusInterval (b : Box) (i : Fin 96) : IntervalRat :=
  roundBox (((boxD b).mul (inverseBox (cosInterval b i))).pow 2)

def tangentInterval (b : Box) (i : Fin 96) : IntervalRat :=
  roundBox ((Smale7.sinEndpoints (angleInterval b i) 10).mul (inverseBox (cosInterval b i)))

theorem geometryInterval_mem {b : Box} {i : Fin 96} (guard : geometryGuard b i = true)
    {d m w : ℝ} (hx : b.Contains d m w) :
    let u := Gauss.node i
    let θ := m+w*u
    d ≠ 0 ∧ cos θ ≠ 0 ∧ w ∈ boxW b ∧ u ∈ actualNode i ∧
      d⁻¹ ∈ inverseBox (boxD b) ∧ (d/cos θ)^2 ∈ radiusInterval b i ∧
      tan θ ∈ tangentInterval b i := by
  obtain ⟨dpos,cpos⟩ := of_decide_eq_true guard
  obtain ⟨dl,dh,ml,mh,wl,wh⟩ := hx
  have dmem : d ∈ boxD b := ordered_mem dl dh
  have wmem : w ∈ boxW b := ordered_mem wl wh
  have umem : Gauss.node i ∈ actualNode i := ordered_mem (Gauss.node_mem i).1 (Gauss.node_mem i).2
  let θ := m+w*Gauss.node i
  have ang : θ ∈ angleInterval b i :=
    mem_roundBox (IntervalRat.mem_add (ordered_mem ml mh) (IntervalRat.mem_mul wmem umem))
  have c : cos θ ∈ cosInterval b i := mem_roundBox (Smale7.cosEndpoints_mem _ _ _ ang)
  have ci : (cos θ)⁻¹ ∈ inverseBox (cosInterval b i) := mem_binv c cpos
  have dp : 0 < ((boxD b).lo : ℝ) := by exact_mod_cast dpos
  have cp : 0 < ((cosInterval b i).lo : ℝ) := by exact_mod_cast cpos
  refine ⟨(dp.trans_le dmem.1).ne',(cp.trans_le c.1).ne',
    wmem,umem, mem_binv dmem dpos,?_,?_⟩
  · apply mem_roundBox
    simpa only [div_eq_mul_inv] using (IntervalRat.mem_pow (IntervalRat.mem_mul dmem ci) 2)
  · apply mem_roundBox
    simpa only [tan_eq_sin_div_cos,div_eq_mul_inv] using
      (IntervalRat.mem_mul (Smale7.sinEndpoints_mem _ _ _ ang) ci)

/-- The host key planner uses the same rational geometry as the kernel check. -/
def proposedIndices (b : Box) (den : ℕ) (i : Fin 96) : List ℕ :=
  let s := radiusInterval b i
  let lo := (⌊s.lo*(den:ℚ)⌋ : ℤ).toNat
  let hi := max lo ((⌈s.hi*(den:ℚ)⌉ : ℤ).toNat - 1)
  List.range' lo (hi+1-lo)

def centerBox (b : Box) : Box :=
  ⟨(b.dl+b.dh)/2,(b.dl+b.dh)/2, (b.ml+b.mh)/2,(b.ml+b.mh)/2,
    (b.wl+b.wh)/2,(b.wl+b.wh)/2⟩

end Smale7.Fast.Profile
