/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalTrialBounds
import PressureTruncation

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Set

private theorem inr_pos : 0 < inradius := by unfold inradius spacing; positivity

theorem reference_facet_distance : clipRadius*cos (π/6) = inradius := by
  rw [cos_pi_div_six,inradius_halfEdge,halfEdge]; ring

theorem hexagon_reference_admissible : Admissible inradius 0 (π/6) := by
  have hhalf : (0.53:ℝ) < inradius := by
    have hs : (1.73:ℝ) ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
    rw [inradius_halfEdge,halfEdge]
    nlinarith [mul_le_mul hs radius_enclosure.1 (by norm_num) (sqrt_nonneg 3)]
  have hπ : (1:ℝ) ≤ sqrt π := le_sqrt_of_sq_le (by linarith [pi_gt_d2])
  refine ⟨?_,le_rfl,by positivity,by linarith [pi_pos],by rw [zero_add,reference_facet_distance],?_⟩
  · have hi := one_div_le_one_div_of_le (by norm_num : 0<(1:ℝ)) hπ
    linarith
  · rw [zero_sub,sin_neg,sin_pi_div_six,div_le_iff₀ (by positivity)]
    have h := mul_le_mul (by norm_num; linarith [pi_gt_d2] : (6:ℝ)≤2*π)
      ((sq_le_sq₀ (by norm_num) inr_pos.le).mpr hhalf.le) (by norm_num) (by positivity)
    linarith

theorem polar_potential {r : ℝ} (hr : 0 < r) (hR : r ≤ clipRadius) (θ : ℝ) :
    thetaPotential (polarPoint r θ)-vertexValue =
      singularRadial r+coreShift+(harmonicField (polarPoint r θ)).re := by
  have hn : ‖polarPoint r θ‖=r := (polarPoint_norm ..).trans (abs_of_pos hr)
  rw [thetaPotential_in_clip (z:=polarPoint r θ) (by rwa [hn]) (norm_pos_iff.mp (by rwa [hn])),hn,coreShift,singularRadial]
  ring

theorem reference_angular_harmonics {r : ℝ} (hr : |r|≤clipRadius) (θ : ℝ) :
    harmonics r ((θ-0)/(π/6)) (π/6) = (harmonicField (polarPoint r θ)).re := by
  rw [harmonics_polar hr,show 6*(π/6)/π=(1:ℝ) by field_simp [pi_ne_zero],
    show π*((θ-0)/(π/6))/6=θ by rw [sub_zero]; field_simp [pi_ne_zero]]
  ring

private theorem polar_reflection {r : ℝ} (hr : |r|≤clipRadius) (θ : ℝ) :
    (harmonicField (polarPoint r |θ|)).re = (harmonicField (polarPoint r θ)).re := by
  by_cases hp : 0≤θ
  · rw [abs_of_nonneg hp]
  rw [abs_of_neg (lt_of_not_ge hp),polar_field hr,polar_field hr]
  apply tsum_congr
  intro k; rw [mul_neg,cos_neg]

theorem reference_facet_trace {θ : ℝ} (ht : θ ∈ Icc (-(π/6)) (π/6)) :
    let L := sectorLength inradius θ
    edgeTrace L = singularRadial L+coreShift+(harmonicField (polarPoint L θ)).re := by
  let L := sectorLength inradius θ
  have hv : θ∈Icc (0-π/6) (0+π/6) := by simpa using ht
  obtain ⟨hc,h₁,hR⟩ := sectorLength_bounds hexagon_reference_admissible hv
  have hL : 0<L := inr_pos.trans_le h₁
  have hLc : L*cos |θ| = inradius := by rw [cos_abs]; exact div_mul_cancel₀ _ hc.ne'
  have ha : |θ| ≤ π/6 := abs_le.mpr ht
  have hs : 0 ≤ sin |θ| := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
  have hsin : sqrt (L^2-inradius^2) = L*sin |θ| := by
    rw [← hLc]
    apply (sqrt_eq_iff_eq_sq (by nlinarith [sin_sq_add_cos_sq |θ|,sq_nonneg (L*sin |θ|),
      show L^2*(sin |θ|^2+cos |θ|^2)=L^2 by rw [sin_sq_add_cos_sq,mul_one]]) (mul_nonneg hL.le hs)).mpr
    nlinarith only [show L^2*(sin |θ|^2+cos |θ|^2)=L^2 by rw [sin_sq_add_cos_sq,mul_one]]
  have he : polarPoint L |θ| = edgeCoordinate (sqrt (L^2-inradius^2)) := by
    rw [hsin,polarPoint,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [edgeCoordinate,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,
      mul_zero,mul_one,zero_add,add_zero,sub_zero] <;> first | exact hLc | rfl
  change edgeTrace L = _
  rw [edgeTrace,if_pos h₁]
  change thetaPotential (edgeCoordinate (sqrt (L^2-inradius^2)))-vertexValue = _
  rw [← he,polar_potential hL hR,polar_reflection (by rwa [abs_of_pos hL])]

theorem reference_trial_eq_lattice {r θ : ℝ} (ht : θ ∈ Icc (-(π/6)) (π/6))
    (hr : 0<r) (hrL : r≤sectorLength inradius θ) :
    trial inradius 0 (π/6) r θ = thetaPotential (polarPoint r θ)-vertexValue := by
  have hv : θ∈Icc (0-π/6) (0+π/6) := by simpa using ht
  have hL := (sectorLength_bounds hexagon_reference_admissible hv).2.2
  have hl : 0<sectorLength inradius θ := hr.trans_le hrL
  have hR := hrL.trans hL
  rw [polar_potential hr hR,trial,trialRegular,reference_angular_harmonics (by rwa [abs_of_pos hr]),
    reference_angular_harmonics (by rwa [abs_of_pos hl]),reference_facet_trace ht]
  ring

theorem reference_sector_area : flatArea inradius 0 (π/6) = 1/6 := by
  have hd : inradius^2=1/(2*sqrt 3) := by
    rw [inradius,spacing,div_pow,sq_sqrt (by positivity)]; ring
  rw [flatArea,zero_add,zero_sub,tan_neg,tan_pi_div_six,hd]
  have hsq := sq_sqrt (by norm_num : (0:ℝ)≤3)
  field_simp [show sqrt 3≠0 by positivity] <;> nlinarith

end SphericalLogEnergy.Sector
