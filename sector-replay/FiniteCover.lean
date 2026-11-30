/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalJets

namespace SectorJet
open Smale7 Smale7.C07 LeanCert.Engine SphericalLogEnergy.Sector

def leafBox (leaf : NumericLeaf) : Box :=
  ⟨leaf.lo 0,leaf.hi 0,leaf.lo 1,leaf.hi 1,leaf.lo 2,leaf.hi 2⟩

def finiteBoxMargin (b : Box) : Prop :=
  ∀ d m w, b.Contains d m w → (1/10000000000 : ℝ) < latticeModel.finiteAction d m w

theorem finiteBox_of_row (leaf : NumericLeaf)
    (hc : envMemDyadic (archivedValue physicalCalibrationEnclosures) (arrayEnv constantInputs))
    (hrow : ∀ constants : ℕ → ℝ, envMemDyadic constants (arrayEnv constantInputs) →
      ∀ x, LeafContains leaf x → (1/10000000000 : ℝ) <
        runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput) :
    finiteBoxMargin (leafBox leaf) := by
  intro d m w hb
  obtain ⟨a,b,c,e,f,g⟩ := hb
  apply physical_leaf_lower leaf hc hrow ![d,m,w]
  intro i
  fin_cases i
  · exact ⟨a,b⟩
  · exact ⟨c,e⟩
  · exact ⟨f,g⟩

/-- A proof at a numerical leaf can come from its jet, a common hull, or
another certified evaluation. Related subtrees are assembled once. -/
def numericalClaims (P : ℕ → Box → Prop) : Tree → Prop
  | .numeric n b => P n b
  | .localRef | .excluded => True
  | .split _ _ l r => numericalClaims P l ∧ numericalClaims P r

theorem claim_of_member {P : ℕ → Box → Prop} {tree : Tree} {n : ℕ} {b : Box}
    (hm : tree.HasNumeric n b) (hp : numericalClaims P tree) : P n b := by
  induction hm with
  | here => exact hp
  | left _ ih => exact ih hp.1
  | right _ ih => exact ih hp.2

end SectorJet
