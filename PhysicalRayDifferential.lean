/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalHarmonicDifferential
import SectorActionNormalization

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set

def rayHarmonicR (m w r θ : ℝ) := ∑' k,rayTermR m w k (r,θ)
def rayHarmonicA (m w r θ : ℝ) := ∑' k,rayTermA m w k (r,θ)

theorem normalized_trial_partials {d m w θ x : ℝ}
    (hw : w≠0) (hA : |6*w/π|≤2.2) (hc : 0<cos θ)
    (hl : 0<sectorLength d θ) (hu : sectorLength d θ<0.631)
    (hx : 0<x) (hx' : x≤1) (hF : DifferentiableAt ℝ edgeTrace (sectorLength d θ)) :
    let L := sectorLength d θ
    let δ := boundaryCorrection d m w θ
    let R := rayHarmonicR m w
    let E := rayHarmonicA m w
    L*deriv (fun r => trialRegular d m w r θ) (L*x) = 2*δ*x+L*R (L*x) θ ∧
    deriv (fun t => trialRegular d m w (L*x) t) θ/x =
      x*((L*(deriv edgeTrace L-(-1/L+π*L)-R L θ)-2*δ)*tan θ-E L θ)+E (L*x) θ/x := by
  let L := sectorLength d θ
  let r := L*x
  let δ := boundaryCorrection d m w θ
  have hn : L≠0 := hl.ne'
  have hr : |r|<0.631 := by
    rw [abs_of_pos (mul_pos hl hx)]
    exact (mul_le_of_le_one_right hl.le hx').trans_lt hu
  have hdL : HasDerivAt (sectorLength d) (L*tan θ) θ := by
    apply ((hasDerivAt_const θ d).div (hasDerivAt_cos θ) hc.ne').congr_deriv
    unfold L sectorLength; rw [tan_eq_sin_div_cos]; ring
  have hq : HasDerivAt singularRadial (-1/L+π*L) L := by
    apply (((hasDerivAt_log hn).neg).add (((hasDerivAt_pow 2 L).const_mul π).div_const 2)).congr_deriv
    ring
  have hRad : HasDerivAt (fun t => harmonics t ((θ-m)/w) w) (rayHarmonicR m w r θ) r := by
    simpa only [rayHarmonicR,id_eq,mul_one,mul_zero,add_zero] using
      harmonic_curve_differential m hw hA (hasDerivAt_id r) (hasDerivAt_const r θ) hr
  have hAng : HasDerivAt (fun t => harmonics r ((t-m)/w) w) (rayHarmonicA m w r θ) θ := by
    simpa only [rayHarmonicA,id_eq,mul_one,mul_zero,zero_add] using
      harmonic_curve_differential m hw hA (hasDerivAt_const θ r) (hasDerivAt_id θ) hr
  have hBoundary : HasDerivAt (fun t => harmonics (sectorLength d t) ((t-m)/w) w)
      (rayHarmonicR m w L θ*(L*tan θ)+rayHarmonicA m w L θ) θ := by
    simpa only [rayHarmonicR,rayHarmonicA,id_eq,mul_one] using
      harmonic_curve_differential m hw hA hdL (hasDerivAt_id θ) (by rwa [abs_of_pos hl])
  have hδ := (((hF.hasDerivAt.comp θ hdL).sub (hq.comp θ hdL)).sub_const coreShift).sub hBoundary
  have hR := (hRad.const_add coreShift).add ((((hasDerivAt_id r).div_const L).pow 2).mul_const δ)
  have hE := (hAng.const_add coreShift).add ((((hasDerivAt_const θ r).div hdL hn).pow 2).mul hδ)
  change L*deriv (fun t => trialRegular d m w t θ) r=_ ∧ deriv (fun t => trialRegular d m w r t) θ/x=_
  constructor
  · rw [show deriv (fun t => trialRegular d m w t θ) r=_ from hR.deriv]
    change L*(rayHarmonicR m w r θ+_)=2*δ*x+L*rayHarmonicR m w r θ
    dsimp only [r,id_eq]
    field_simp [hn] <;> ring
  · rw [show deriv (fun t => trialRegular d m w r t) θ=_ from hE.deriv]
    change (rayHarmonicA m w r θ+_)/x = x*((L*(deriv edgeTrace L-(-1/L+π*L)-rayHarmonicR m w L θ)-2*δ)*tan θ-
      rayHarmonicA m w L θ)+rayHarmonicA m w r θ/x
    change (rayHarmonicA m w r θ + _) / x = _
    simp only [Pi.sub_apply,Pi.div_apply,Pi.pow_apply,Function.comp_apply,id_eq]
    try simp only [show sectorLength d θ=L by rfl,show edgeTrace L-singularRadial L-coreShift-harmonics L ((θ-m)/w) w=δ by rfl]
    dsimp only [r]
    field_simp [hn,hx.ne'] <;> ring

end SphericalLogEnergy.Sector
