/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorHarmonicCoefficients

noncomputable section
namespace SphericalLogEnergy.Sector

local instance : Inhabited RationalBall := ⟨⟨0,0⟩⟩

/-- Rational enclosures for the twelve coefficients for use in the pressure integral. -/
def pressureHarmonics : Array RationalBall := #[
  ⟨63469179871246181460530504/10^26,2/10^25⟩,
  ⟨21127640525499657941117269/10^26,2/10^25⟩,
  ⟨9133432931546531170015257/10^26,2/10^25⟩,
  ⟨4449471528203999254056845/10^26,2/10^25⟩,
  ⟨2312008578910992615668529/10^26,2/10^25⟩,
  ⟨1251411441236604650439410/10^26,2/10^25⟩,
  ⟨696699061573440093241274/10^26,2/10^25⟩,
  ⟨395954400302382979151288/10^26,2/10^25⟩,
  ⟨228604379600557451260033/10^26,2/10^25⟩,
  ⟨133634610101581268982636/10^26,2/10^25⟩,
  ⟨78907477617816381205702/10^26,2/10^25⟩,
  ⟨46980917613836936965678/10^26,2/10^25⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pressureHarmonic_checks : ∀ i : Fin 12,
    let a := harmonicBall i
    let b := pressureHarmonics[i.val]!
    |a.center-b.center|+a.error ≤ b.error := by decide +kernel

theorem pressureHarmonics_mem (i : Fin 12) :
    pressureHarmonics[i.val]!.mem (latticeHarmonic (harmonicOrder i)) := by
  have h := harmonicBall_mem i
  unfold RationalBall.mem at h
  have hb := (Rat.cast_le (K:=ℝ)).mpr (pressureHarmonic_checks i)
  push_cast at hb
  apply (abs_sub_le _ ((harmonicBall i).center:ℝ) _).trans
  linarith only [h,hb]

end SphericalLogEnergy.Sector
