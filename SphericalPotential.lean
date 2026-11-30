/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EnergyMinimum

noncomputable section
namespace SphericalLogEnergy
open Finset Real Filter Set
open scoped Topology

def configurationPotential {N : ℕ} (X : Configuration N) (p : Point) : ℝ :=
  ∑ i, -log (dist p (X i))

def regularPotential {N : ℕ} (X : Configuration N) (i : Fin N) (p : Point) : ℝ :=
  ∑ j ∈ univ.erase i, -log (dist p (X j))

theorem remove_log_pole {N : ℕ} (X : Configuration N) (i : Fin N) (p : Point) :
    configurationPotential X p+log (dist p (X i)) = regularPotential X i p := by
  rw [configurationPotential,← add_sum_erase _ _ (mem_univ i)]
  unfold regularPotential
  ring

theorem regularPotential_continuousAt {N : ℕ} {X : Configuration N} (hi : Function.Injective X)
    (i : Fin N) : ContinuousAt (regularPotential X i) (X i) := by
  unfold ContinuousAt regularPotential
  apply tendsto_finsetSum
  intro j hj
  exact ((continuousAt_id.dist continuousAt_const).log
    (dist_ne_zero.mpr (hi.ne (ne_of_mem_erase hj).symm))).neg

theorem configuration_regular_part {N : ℕ} {X : Configuration N} (hi : Function.Injective X)
    (i : Fin N) :
    Tendsto (fun p => configurationPotential X p+log (dist p (X i)))
      (𝓝[≠] (X i)) (𝓝 (regularPotential X i (X i))) := by
  simp_rw [remove_log_pole]
  exact (regularPotential_continuousAt hi i).continuousWithinAt.tendsto

theorem sum_regular_parts {N : ℕ} (X : Configuration N) :
    ∑ i, regularPotential X i (X i) = orderedEnergy X := rfl

end SphericalLogEnergy
