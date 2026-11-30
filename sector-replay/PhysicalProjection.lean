/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CanonicalFormula
import SectorAccumulator
import PhysicalMatching
import Smale7.ArchivedInputMembership

noncomputable section
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector

private theorem slot_values : ∀ j : Fin 69, canonicalSlot[j.val]! =
    (if j.val<5 then j.val else if j.val<9 then j.val+1 else j.val+2) := by decide +kernel

theorem certified_slot (i : Fin 96) (j : Fin 69) :
    nodeSlot i.val canonicalSlot[j.val]! = fullSlot i j.val := by
  rw [slot_values]
  unfold nodeSlot fullSlot
  split_ifs <;> omega

private theorem fullSlot_lt (i : Fin 96) (j : Fin 69) : fullSlot i j.val < 2541 := by
  have hj := j.isLt
  have hi := i.isLt
  unfold fullSlot
  split_ifs <;> omega

private theorem physical_slot_value (h : CalibrationEnclosures) (x : Parameters3) (i : Fin 96) (j : Fin 69) :
    sectorEnv (archivedValue h) x (fullSlot i j.val) = localPhysical h i x j.val := by
  by_cases hj : j.val<3
  · have he : fullSlot i j.val=j.val := by simp [fullSlot,show j.val<5 by omega]
    simp only [sectorEnv,localPhysical,he,dif_pos hj]
  · have he : ¬ fullSlot i j.val < 3 := by unfold fullSlot; split_ifs <;> omega
    simp only [sectorEnv,localPhysical,dif_neg he,dif_neg hj]

/-- Transfer one independently checked register map to the physical quadrature summand. -/
theorem projected_physical (h : CalibrationEnclosures) (x : Parameters3) (i : Fin 96) (ρ : ℕ → ℕ)
    (mapIn : ∀ j : Fin 69,ρ j.val = nodeSlot i.val canonicalSlot[j.val]!)
    (mapOut : ρ 1257 = nodeRegister i.val)
    (hp : ∀ v : ℕ → ℝ,runReal weightedNode.code 69 (fun j => runReal sectorProgram 2541 v (ρ j)) =
      (fun j => runReal sectorProgram 2541 v (ρ j))) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister i.val) =
      Gauss.weight i*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i) := by
  let v := sectorEnv (archivedValue h) x
  let f := fun j => runReal sectorProgram 2541 v (ρ j)
  have hp' : runReal weightedNode.code 69 f = f := hp v
  have hn := weightedNode_eq f
  change runReal weightedNode.code 69 f 1257 = realArithmetic.weighted (runReal weightedNode.code 69 f) at hn
  rw [hp'] at hn
  have hv (j : ℕ) (hj : j<69) : f j = localPhysical h i x j := by
    change runReal sectorProgram 2541 v (ρ j) = _
    rw [mapIn ⟨j,hj⟩,certified_slot i ⟨j,hj⟩,runReal_preserves_inputs _ _ _ (fullSlot_lt i ⟨j,hj⟩)]
    exact physical_slot_value h x i ⟨j,hj⟩
  rw [←mapOut]
  exact hn.trans (node_physical_value h i x f hv)

end Smale7.C07
