/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalTrialCut
import ClippedSectorIntervals

noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy
open Sector

theorem angle_in_centered_chart (x : Point) (z : ℂ) :
    angularSeparation x (chartPoint (-x) z) = 2*arctan ‖z‖ := by
  unfold angularSeparation
  rw [←siteCosine_eq_inner,siteCosine_chart]
  have hc : cos (2*arctan ‖z‖)=(1-‖z‖^2)/(1+‖z‖^2) := by
    rw [cos_two_mul,Real.cos_arctan,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  rw [←hc,Real.arccos_cos (by positivity) (by linarith [Real.arctan_lt_pi_div_two ‖z‖])]

theorem geodesic_cut_on_ray {N : ℕ} (X : Configuration N) (i : Fin N) {z : ℂ}
    (hi : chartPoint (-(X i)) z ∈ voronoiCell X i) {ε : ℝ} (hε : ε ∈ Ico 0 π) :
    chartPoint (-(X i)) z ∈ geodesicExterior X ε ↔ tan (ε/2) ≤ ‖z‖ := by
  refine (show chartPoint (-(X i)) z ∈ geodesicExterior X ε ↔ ε ≤ angularSeparation (X i) (chartPoint (-(X i)) z) from ?_).trans ?_
  · constructor
    · exact fun hh => hh i
    · intro hh j
      have hnear := hi j
      have hnum := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hnear
      have hcos : siteCosine (X j) (chartPoint (-(X i)) z) ≤ siteCosine (X i) (chartPoint (-(X i)) z) := by
        unfold siteCosine; linarith
      rw [siteCosine_eq_inner,siteCosine_eq_inner] at hcos
      exact hh.trans (Real.antitone_arccos hcos)
  · rw [angle_in_centered_chart]
    have htan := Real.arctan_tan (by linarith [hε.1,Real.pi_pos] : -(π/2)<ε/2) (by linarith [hε.2])
    conv_rhs => rw [←Real.arctan_strictMono.le_iff_le,htan]
    constructor <;> intro h <;> linarith

/-- The geodesic cutoff ε becomes exactly ρ tan ε in the lattice units of
the manuscript. This also identifies the logarithmic rescaling at zero. -/
theorem gnomonic_cutoff (ρ ε : ℝ) : gnomonicRadius ρ (tan (ε/2))=ρ*tan ε := by
  nth_rw 2 [show ε=2*(ε/2) by ring]
  rw [Real.tan_two_mul,gnomonicRadius]
  ring

theorem radial_cutoff_log {ρ : ℝ} (hρ : 0<ρ) :
    Tendsto (fun ε => log (ρ*tan ε) - log ε) (𝓝[>] 0) (𝓝 (log ρ)) := by
  have hh := (Real.hasDerivAt_tan (by simp : cos 0 ≠ 0)).tendsto_slope
  have ht : Tendsto (fun t : ℝ => tan t/t) (𝓝[>] 0) (𝓝 1) := by
    have hh' := hh.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ ({0}:Set ℝ)ᶜ from fun _ h => ne_of_gt h))
    have he : slope tan 0 = (fun t : ℝ => tan t/t) := by
      funext t
      simp [slope_def_field]
    simpa [he] using hh'
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<tan t/t := ht.eventually (Ioi_mem_nhds zero_lt_one)
  have he := ((tendsto_const_nhds (x := ρ)).mul ht).log (by simpa using hρ.ne')
  apply (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (log ρ)) from by simpa using he).congr'
  filter_upwards [self_mem_nhdsWithin,hpos] with t ht ht'
  have htz : t ≠ 0 := (show 0<t from ht).ne'
  have hnn : tan t ≠ 0 := (div_ne_zero_iff.mp ht'.ne').1
  rw [←mul_div_assoc,Real.log_div (mul_ne_zero hρ.ne' hnn) htz]

theorem gnomonic_on_ray {ρ s : ℝ} {u : ℂ} (hu : ‖u‖=1) (hs : 0≤s) :
    gnomonic ρ (s • u) = gnomonicRadius ρ s • u := by
  rw [gnomonic,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,hu,mul_one,smul_smul,gnomonicRadius]
  congr 1
  ring

theorem placed_on_ray {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) {s : ℝ} (hsl : 0<s) (hsh : s<1) {u : ℂ} (hu : ‖u‖=1)
    (hcut : gnomonicRadius (densityScale N) s ≤ cellExit (siteSet X i (densityScale N)) clipRadius u) :
    placedTrial hN X (chartPoint (-(X i)) (s • u)) =
      clippedTrialRay (siteSet X i (densityScale N)) clipRadius u (gnomonicRadius (densityScale N) s) := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  let r := gnomonicRadius ρ s
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have hR : 0<clipRadius := by unfold clipRadius radiusSq; positivity
  have hden : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hsh) (show 0<1+s by linarith)]
  have hr : 0<r := div_pos (by dsimp [ρ]; positivity) hden
  have hn (a : ℂ) (ha : a ∈ S) : a≠0 := by
    have hh := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
    rintro rfl; rw [norm_zero] at hh; exact (not_le.mpr (by positivity)) hh
  have hzs : ‖s • u‖=s := by simp [hu,abs_of_pos hsl]
  have hflat := (clipped_cell_on_ray S hn hR hu hr.le).mpr hcut
  have hcoords := (clipped_spherical_cell_chart X i hρ hR.le (z := s • u) (hzs.trans_lt hsh)).mpr (by rw [gnomonic_on_ray hu hsl.le]; simpa only [S,siteSet,Set.Finite.coe_toFinset] using hflat)
  rw [placedTrial_on_cell hN hx hs hcoords.2,cellTrial,if_pos hcoords.1]
  have hz : flatCoordinate ρ (X i) (chartPoint (-(X i)) (s • u))=r • u := by
    rw [flatCoordinate,centeredCoord,coordinateExtension_chartPoint,gnomonic_on_ray hu hsl.le]
  have he : ‖r • u‖=r := by simp [hu,abs_of_pos hr]
  have hd : flatDirection (r • u)=u := by rw [flatDirection,he,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  rw [hz,he,hd]

end SphericalLogEnergy
