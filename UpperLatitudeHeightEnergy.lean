/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeRows
import UpperLatitudeHeightMeans
import SphericalEnergy

noncomputable section
namespace SphericalLogEnergy.Latitude
open Finset Real Set

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- All row logarithms collapse exactly to the midpoint entropy after
background and self-energy normalization. -/
theorem rowBaseline_normalized (n : ι → ℕ) {N : ℝ} (hN : 0<N)
    (total : (∑ i, (n i:ℝ))=N) (hn : ∀ i, 0<n i) :
    (rowBaseline n (rowHeight n N) - background*N^2 + N/2*log N)/N =
      heightCoefficient n N (rowHeight n N) :=
  meanChord_sum_normalized n hN total hn

/-- A finite physical competitor at the prescribed prefix midpoints. The
staggered interaction of the rows is retained with its exact factor of two. -/
theorem normalizedCoefficient_le_height_for_phase {b N : ℕ} (p : Point) (n : ι → ℕ)
    (hN : 0<N) (total : ∑ i, n i = N) (hn : ∀ i, 0<n i) (group : ι → Fin b)
    (mono : Monotone group) (equal : ∀ i j, group i=group j → n i=n j)
    (phase : ι → ℕ) (phaseOrder : ∀ i j, i<j → group i=group j → phase i ≤ phase j) :
    normalizedCoefficient N ≤ heightCoefficient n N (rowHeight n N) -
      2*indexedRunCorrection n (rowHeight n N) group phase/N := by
  have hN' : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have total' : ∑ i, (n i:ℝ) = N := by exact_mod_cast total
  have energy := minimum_le_row_formula_for_phase p n hn (rowHeight n N) (fun i => rowHeight_mem n hN' total' hn i)
    (rowHeight_strictMono n hN' hn) group mono equal phase phaseOrder
  rw [total] at energy
  rw [←rowBaseline_normalized n hN' total' hn, normalizedCoefficient, ←sub_div]
  apply div_le_div_of_nonneg_right _ hN'.le
  linarith only [energy]

theorem normalizedCoefficient_le_height_of_runs {s b N : ℕ} (p : Point) (n : Fin s → ℕ)
    (hN : 0<N) (total : ∑ i, n i = N) (hn : ∀ i, 0<n i) (group : Fin s → Fin b)
    (mono : Monotone group) (equal : ∀ i j, group i=group j → n i=n j) :
    normalizedCoefficient N ≤ heightCoefficient n N (rowHeight n N) -
      2*runCorrection n (rowHeight n N) group/N :=
  normalizedCoefficient_le_height_for_phase p n hN total hn group mono equal Fin.val
    (fun _ _ h _ => h.le)

end SphericalLogEnergy.Latitude
