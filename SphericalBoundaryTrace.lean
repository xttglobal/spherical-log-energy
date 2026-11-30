/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalAtlasGreen
import Mathlib.MeasureTheory.Integral.CircleAverage

noncomputable section
open Metric Filter Set Real
open scoped Topology
namespace SphericalLogEnergy

/-- Physical chord radius of a circle of stereographic radius r about its site. -/
def boundaryChord (r : ℝ) := 2*|r|/√(1+r^2)

theorem oppositeChart_dist_origin (p : Point) (z : ℂ) :
    dist (oppositeChart p z) p = boundaryChord ‖z‖ := by
  calc dist (oppositeChart p z) p = dist (chartPoint p z) (chartPoint p 0) := by
          simpa only [oppositeChart_zero] using oppositeChart_dist p z 0
       _ = _ := by rw [chartPoint_dist]; simp [boundaryChord,chartScale]; ring

private theorem eventual_circleAverage {f h : ℂ → ℝ} (hg : f =ᶠ[𝓝 0] h) :
    (circleAverage f 0) =ᶠ[𝓝 0] circleAverage h 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hg
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  apply circleAverage_congr_sphere
  intro z hz
  apply hs
  rw [Metric.mem_ball,show dist z 0 = |t| from hz]
  simpa [Real.dist_eq] using ht

private def clippedRegular {N : ℕ} (X : Configuration N) (i : Fin N) (y : Point) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, -log (max (dist (X i) (X j)/2) (dist y (X j)))

private theorem clipped_continuous {N : ℕ} {X : Configuration N} (hi : Function.Injective X) (i : Fin N) :
    Continuous (clippedRegular X i) := by
  apply continuous_finsetSum
  intro j hj
  have hd := dist_pos.mpr (hi.ne (Finset.ne_of_mem_erase hj).symm)
  exact (((continuous_const.max (continuous_id.dist continuous_const)).log
    (fun y => (lt_of_lt_of_le (half_pos hd) (le_max_left _ (dist y (X j)))).ne')).neg)

private theorem regular_eventually_clipped {N : ℕ} {X : Configuration N} (hi : Function.Injective X)
    (i : Fin N) : regularPotential X i =ᶠ[𝓝 (X i)] clippedRegular X i := by
  have h (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
      ∀ᶠ y in 𝓝 (X i), dist (X i) (X j)/2 ≤ dist y (X j) := by
    have hd := dist_pos.mpr (hi.ne (Finset.ne_of_mem_erase hj).symm)
    exact ((continuous_id.dist continuous_const).continuousAt.eventually_const_lt (half_lt_self hd)).mono
      fun _ h => h.le
  filter_upwards [(Finset.eventually_all _).mpr h] with y hy
  exact Finset.sum_congr rfl (fun j hj => by rw [max_eq_right (hy j hj)])

/-- Limiting boundary term from excising a genuine spherical cap. The trial
has a shared logarithmic pole and a continuous regular correction. -/
theorem spherical_boundary_regular_limit {N : ℕ} {X : Configuration N} (hi : Function.Injective X)
    (i : Fin N) {g : Point → ℝ} (hg : Continuous g) :
    Tendsto (fun r : ℝ => circleAverage (fun z : ℂ =>
      configurationPotential X (oppositeChart (X i) z) + g (oppositeChart (X i) z) + log (boundaryChord r)) 0 r)
      (𝓝 0) (𝓝 (regularPotential X i (X i) + g (X i))) := by
  let q := oppositeChart (X i)
  let F := fun z => regularPotential X i (q z) + g (q z)
  let H := fun z => clippedRegular X i (q z) + g (q z)
  have hq : Continuous q := (oppositeChart_lipschitz _).continuous
  have h0 : q 0 = X i := oppositeChart_zero _
  have hloc : F =ᶠ[𝓝 (0:ℂ)] H :=
    (((regular_eventually_clipped hi i).comp_tendsto (h0 ▸ hq.continuousAt.tendsto))).add EventuallyEq.rfl
  have hval : H 0 = regularPotential X i (X i) + g (X i) := by
    rw [← hloc.self_of_nhds]; simp [F,h0]
  have hc : Continuous H := ((clipped_continuous hi i).comp hq).add (hg.comp hq)
  have ht : Tendsto (circleAverage F 0) (𝓝 0) (𝓝 (regularPotential X i (X i)+g (X i))) := by
    apply Tendsto.congr' (eventual_circleAverage hloc).symm
    simpa [hval] using (hc.circleAverage (c := 0)).continuousAt (x := 0) |>.tendsto
  apply ht.congr
  intro r
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖ = |r| := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  have hd : dist (q z) (X i) = boundaryChord r := by
    rw [oppositeChart_dist_origin,hn]; simp [boundaryChord]
  have e := remove_log_pole X i (q z)
  rw [hd] at e
  dsimp only [F]
  linarith

/-- Boundary renormalization of the full configuration recovers exactly the
ordered pair interaction, plus the values of the common regular correction. -/
theorem configuration_boundary_regular_limit {N : ℕ} {X : Configuration N}
    (hi : Function.Injective X) {g : Point → ℝ} (hg : Continuous g) :
    Tendsto (fun r : ℝ => ∑ i, circleAverage (fun z : ℂ =>
      configurationPotential X (oppositeChart (X i) z) + g (oppositeChart (X i) z) + log (boundaryChord r)) 0 r)
      (𝓝 0) (𝓝 (orderedEnergy X + ∑ i, g (X i))) := by
  rw [← sum_regular_parts,← Finset.sum_add_distrib]
  exact tendsto_finsetSum _ fun i _ => spherical_boundary_regular_limit hi i hg

end SphericalLogEnergy
