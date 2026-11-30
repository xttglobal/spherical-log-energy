/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalRayDifferential
import PhysicalModeSplit
import RealEdgeError
import InteriorProfiles
import ContourReal
import SectorEdgeRegularity

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

theorem physical_trace_cast {L : ℝ} (hL : 0<L) (hl : 0.036<L^2) (hu : L^2<0.49)
    (hs : |L^2-inradius^2|<0.23) :
    (edgeTrace L:ℂ)=finiteTraceC ((L:ℂ)^2) (log (L^2):ℝ)+traceCorrection ((L:ℂ)^2) ∧
    ((deriv edgeTrace L:ℝ):ℂ)=2*(L:ℂ)*(finiteTraceSlopeC ((L:ℂ)^2)-deriv edgeLogError ((L:ℂ)^2)) := by
  obtain ⟨h1,h2,h3⟩ := edge_reference_radius_band
  rw [←Complex.ofReal_pow,finiteTraceC_real hl.le hu.le,finiteTraceSlopeC_real,
    physical_edge_error_identity hL.le hl.le hu.le hs.le,physical_edge_derivative hL hl hu hs]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,
    real_edgeLogError hl.le hu.le hs.le,real_edgeLogError h1 h2 h3,real_edgeLogError_deriv hl hu hs,traceCorrection]
  constructor
  · ring
  · trivial

theorem physical_boundary_cast {d m w u : ℝ} (hw : w≠0) (hA : |6*w/π|≤2.2)
    (hL : 0<sectorLength d (m+w*u)) (hR : sectorLength d (m+w*u)<0.631)
    (hl : 0.036<(sectorLength d (m+w*u))^2)
    (hs : |(sectorLength d (m+w*u))^2-inradius^2|<0.23) :
    let θ := m+w*u
    let L := sectorLength d θ
    let A := ((6*w/π:ℝ):ℂ)
    (boundaryCorrection d m w θ:ℂ) =
      contourDelta ((L:ℂ)^2) (log (L^2):ℝ) A u+deltaCorrection L A u := by
  let θ := m+w*u
  let L := sectorLength d θ
  let A := ((6*w/π:ℝ):ℂ)
  have hrad : L^2<0.49 := ((sq_lt_sq₀ hL.le (by norm_num)).mpr hR).trans (by norm_num)
  have hL' : 0<L := hL
  have hF := (physical_trace_cast hL' hl hrad hs).1
  have h₁ : ‖(L:ℂ)‖≤0.631 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL'] using hR.le
  have h₂ : ‖A‖≤2.2 := by simpa only [A,Complex.norm_real,Real.norm_eq_abs] using hA
  have hH := harmonic_value_split u h₁ h₂
  have hq : (singularRadial L:ℂ) = -((log (L^2):ℝ):ℂ)/2+(π:ℂ)*(L:ℂ)^2/2 := by
    unfold singularRadial; rw [log_pow]; push_cast; ring
  have hθ : (θ-m)/w=u := by dsimp [θ]; field_simp; ring
  change ((edgeTrace L-singularRadial L-coreShift-harmonics L ((θ-m)/w) w:ℝ):ℂ) =
    contourDelta ((L:ℂ)^2) (log (L^2):ℝ) A u+deltaCorrection L A u
  rw [hθ]
  simp only [Complex.ofReal_sub,hF,hq,hH,contourDelta,deltaCorrection]
  ring

theorem physical_profiles_cast {d m w u x : ℝ} (hw : w≠0) (hA : |6*w/π|≤2.2)
    (hc : 0<cos (m+w*u)) (hL : 0<sectorLength d (m+w*u)) (hR : sectorLength d (m+w*u)<0.631)
    (hl : 0.036<(sectorLength d (m+w*u))^2) (hs : |(sectorLength d (m+w*u))^2-inradius^2|<0.23)
    (hx : 0<x) (hx' : x≤1) :
    let θ := m+w*u
    let L := sectorLength d θ
    let s := (L:ℂ)^2
    let ell := ((log (L^2):ℝ):ℂ)
    let A := ((6*w/π:ℝ):ℂ)
    let T := ((tan θ:ℝ):ℂ)
    ((L*deriv (fun r => trialRegular d m w r θ) (L*x):ℝ):ℂ)=
      finiteRadialProfile s ell A u x+omittedRadialProfile L A u x ∧
    ((deriv (fun t => trialRegular d m w (L*x) t) θ/x:ℝ):ℂ)=
      finiteAngularProfile s ell A T u x+omittedAngularProfile L A T u x := by
  let θ := m+w*u
  let L := sectorLength d θ
  let A := ((6*w/π:ℝ):ℂ)
  let δ := boundaryCorrection d m w θ
  let T := ((tan θ:ℝ):ℂ)
  have hu : L^2<0.49 := ((sq_lt_sq₀ hL.le (by norm_num)).mpr hR).trans (by norm_num)
  have hL' : 0<L := hL
  have hF := (physical_trace_cast hL' hl hu hs).2
  have hδ : (δ:ℂ)=contourDelta ((L:ℂ)^2) (log (L^2):ℝ) A u+deltaCorrection L A u :=
    physical_boundary_cast (u:=u) hw hA hL hR hl hs
  have hspacing : 1≤spacing := by
    unfold spacing; apply le_sqrt_of_sq_le; rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  have hdf := (edgeTrace_smoothAt hL (hR.trans_le (by linarith only [hspacing]))).differentiableAt (by simp)
  obtain ⟨hX,hY⟩ := normalized_trial_partials (m:=m) hw hA hc hL hR hx hx' hdf
  change L*deriv (fun r => trialRegular d m w r θ) (L*x)=2*δ*x+L*rayHarmonicR m w (L*x) θ at hX
  have hp : |L*x|≤0.631 := by rw [abs_of_pos (mul_pos hL hx)]; exact (mul_le_of_le_one_right hL.le hx').trans hR.le
  obtain ⟨hRx,hEx⟩ := harmonic_partials_split m u hw hx.ne' hA hp
  obtain ⟨hR₁,hE₁⟩ := harmonic_partials_split (L:=L) (x:=1) m u hw one_ne_zero hA
    (by rw [mul_one,abs_of_pos hL]; exact hR.le)
  simp only [mul_one,Complex.ofReal_one,one_pow,div_one] at hR₁ hE₁
  have hbr : ((L*rayHarmonicR m w L θ:ℝ):ℂ)=_ := hR₁
  have hbe : (rayHarmonicA m w L θ:ℂ)=_ := hE₁
  have hxR : ((L*rayHarmonicR m w (L*x) θ:ℝ):ℂ) =
      (∑ k,(harmonicOrder k:ℂ)*modeDC ((L:ℂ)^2) A u k*(x:ℂ)^(harmonicOrder k-1))+
        tailRadial L A u x := hRx
  have hxE : ((rayHarmonicA m w (L*x) θ/x:ℝ):ℂ)=_ := hEx
  have hB : L*(deriv edgeTrace L-(-1/L+π*L)-rayHarmonicR m w L θ)-2*δ=
      L*deriv edgeTrace L+1-π*L^2-(L*rayHarmonicR m w L θ)-2*δ := by
    have h : L*(-1/L)=-1 := by rw [mul_comm,div_mul_cancel₀ _ hL'.ne']
    linear_combination -h
  change ((L*deriv (fun r => trialRegular d m w r θ) (L*x):ℝ):ℂ)=
      finiteRadialProfile ((L:ℂ)^2) (log (L^2):ℝ) A u x+omittedRadialProfile L A u x ∧
    ((deriv (fun t => trialRegular d m w (L*x) t) θ/x:ℝ):ℂ)=
      finiteAngularProfile ((L:ℂ)^2) (log (L^2):ℝ) A T u x+omittedAngularProfile L A T u x
  constructor
  · rw [hX,Complex.ofReal_add,hxR]
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,hδ,finiteRadialProfile,omittedRadialProfile]
    ring
  · rw [hY,hB,Complex.ofReal_add,hxE]
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_ofNat] at hbr ⊢
    rw [hF,hbr,hbe,hδ]
    simp only [finiteAngularProfile,omittedAngularProfile,angularCorrection,contourAngularDelta]
    ring

end SphericalLogEnergy.Sector
