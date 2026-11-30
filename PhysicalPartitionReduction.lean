/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArchivedPartition
import SphericalCalibratedLower
import UpperLatitudeCoefficient

noncomputable section
namespace SphericalLogEnergy
open Sector

/-- The two obligations left by the original partition are the full central
neighborhood and the identified numeric boxes, restricted to physical inputs. -/
theorem physical_results_of_partition
    (localMargin : ∀ d m w, Admissible d m w → localBox.Contains d m w → 0≤exactMargin d m w)
    (numericMargin : ∀ line box, Archive.branch1.HasNumeric line box →
      ∀ d m w, Admissible d m w → box.Contains d m w → 0≤exactMargin d m w) :
    TheoremA ∧ TheoremB ∧ CorollaryC := by
  have hA : TheoremA := by
    apply theoremA_of_physical_sectors
    intro d m w ha
    obtain hlocal | ⟨line,box,hleaf,hbox⟩ := Archive.cover ha
    · exact localMargin d m w ha hlocal
    · exact numericMargin line box hleaf d m w ha hbox
  have hB := theoremB_of_A hA
  exact ⟨hA,hB,corollaryC_of_bounds hB beterminSandierUpper⟩

end SphericalLogEnergy
