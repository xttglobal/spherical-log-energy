/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalTrialBounds
import EdgeTraceSlope

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set

private theorem clip_pos : 0<clipRadius := by linarith [radius_enclosure.1]

private theorem singular_slope {r : ℝ} (hr : 0<r) :
    HasDerivAt singularRadial (-1/r+π*r) r := by
  apply (((hasDerivAt_log hr.ne').neg).add (((hasDerivAt_pow 2 r).const_mul π).div_const 2)).congr_deriv
  ring

private theorem length_slope {d θ : ℝ} (hc : 0 < cos θ) :
    HasDerivAt (sectorLength d) (sectorLength d θ*tan θ) θ := by
  apply ((hasDerivAt_const θ d).div (hasDerivAt_cos θ) hc.ne').congr_deriv
  unfold sectorLength; rw [tan_eq_sin_div_cos]; ring

private theorem tan_bound {d m w θ : ℝ} (ha : Admissible d m w) (ht : θ ∈ Icc (m-w) (m+w)) : |tan θ| ≤ 3 := by
  obtain ⟨hc,_,hL⟩ := sectorLength_bounds ha ht
  have hd : (0.282:ℝ) ≤ d := by linarith [separation_radius_lower.trans ha.distance]
  have he := (div_le_iff₀ hc).mp hL
  have hh := mul_le_mul_of_nonneg_right radius_enclosure.2 hc.le
  rw [tan_eq_sin_div_cos,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  linarith [abs_sin_le_one θ]

private theorem inverse_length {d m w θ : ℝ} (ha : Admissible d m w) (ht : θ ∈ Icc (m-w) (m+w)) :
    (sectorLength d θ)^2 ≥ 500/6300 := by
  have hd : 0.282 ≤ sectorLength d θ := by linarith [separation_radius_lower.trans (ha.distance.trans (sectorLength_bounds ha ht).2.1)]
  nlinarith [sq_nonneg (sectorLength d θ-0.282)]

theorem straight_trial_radial_bound {d m w r θ : ℝ} (ha : Admissible d m w) (hw : 0<w)
    (ht : θ ∈ Icc (m-w) (m+w)) (hr : 0<r) (hrL : r≤sectorLength d θ) (hR : r<clipRadius) :
    |deriv (fun s => trial d m w s θ) r| ≤ 21/r+800*r := by
  let L := sectorLength d θ
  let δ := boundaryCorrection d m w θ
  have hL : 0<L := hr.trans_le hrL
  have hx : |id r| < clipRadius := by simpa [abs_of_pos hr] using hR
  obtain ⟨v,hv,hvb⟩ := harmonics_curve_slope ha hw (hasDerivAt_id r) (hasDerivAt_const r θ) hx
  have vb : |v| ≤ 11/clipRadius := by simpa using hvb
  have hh := (singular_slope hr).add (((hv.const_add coreShift).add ((((hasDerivAt_id r).div_const L).pow 2).mul_const δ)))
  have HH : deriv (fun s => trial d m w s θ) r = (-1/r+π*r)+(v+2*r*δ/L^2) := by
    apply hh.deriv.trans; dsimp; ring
  have vbr := vb.trans (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤11) hr hR.le)
  have hδ : |δ| ≤ 30 := boundaryCorrection_bound ha ht
  have hI := inverse_length ha ht
  have H : |2*r*δ/L^2| ≤ 790*r := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos (by norm_num) hr),abs_of_pos (sq_pos_of_pos hL),div_le_iff₀ (sq_pos_of_pos hL)]
    have hδ' := mul_le_mul_of_nonneg_left hδ (mul_nonneg (by norm_num : (0:ℝ)≤2) hr.le)
    have hL' : (60:ℝ) ≤ 790*L^2 := by linarith
    nlinarith only [hδ',mul_le_mul_of_nonneg_right hL' hr.le]
  rw [HH]
  apply (abs_add_le ..).trans
  have h₁ := abs_add_le (-1/r) (π*r)
  rw [abs_div,abs_neg,abs_one,abs_of_pos hr,abs_mul,abs_of_pos pi_pos,abs_of_pos hr] at h₁
  have hk : 1/r+11/r ≤ 21/r := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hr.le
  linarith only [h₁,hk,mul_le_mul_of_nonneg_right pi_lt_d2.le hr.le,abs_add_le v (2*r*δ/L^2),vbr,H,hr]

theorem facetCorrection_slope {d m w θ : ℝ} (ha : Admissible d m w) (hw : 0<w)
    (ht : θ ∈ Icc (m-w) (m+w)) (hR : sectorLength d θ < clipRadius) :
    ∃ b, HasDerivAt (boundaryCorrection d m w) b θ ∧
      |b-2*boundaryCorrection d m w θ*tan θ| ≤ 500 := by
  let L := sectorLength d θ
  let T := tan θ
  have ⟨hc,hd,_⟩ := sectorLength_bounds ha ht
  have hL : 0<L := (by positivity : 0<1/sqrt π/2).trans_le (ha.distance.trans hd)
  have hl := length_slope (d:=d) hc
  have hx : |sectorLength d θ| < clipRadius := by rwa [abs_of_pos hL]
  obtain ⟨v,hv,hvb⟩ := harmonics_curve_slope ha hw hl (hasDerivAt_id θ) hx
  have hi : |v| ≤ 11*|T|+3 := by
    have hA := harmonic_width ha
    have A : (6*w/π)*L ≤ 3*clipRadius :=
      (mul_le_mul hA.2 hR.le hL.le (by norm_num)).trans (by linarith [clip_pos])
    change |v| ≤ (11*|L*T|+(6*w/π)*|L| *|1|)/clipRadius at hvb
    simp only [abs_mul,abs_of_pos hL,abs_one,mul_one] at hvb
    apply hvb.trans
    apply (div_le_iff₀ clip_pos).mpr
    nlinarith only [A,mul_le_mul_of_nonneg_right hR.le (abs_nonneg T)]
  have hs : L < Triangular.spacing := by
    have hd₀ : (0.53:ℝ) < inradius := by
      rw [inradius_halfEdge,halfEdge]
      have h : (1.73:ℝ) ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
      nlinarith [mul_le_mul h radius_enclosure.1 (by norm_num) (sqrt_nonneg 3)]
    unfold inradius at hd₀
    linarith [radius_enclosure.2]
  have hF := (edgeTrace_smoothAt hL hs).differentiableAt (by simp)
  have hcurve := (((hF.hasDerivAt.comp θ hl).sub ((singular_slope hL).comp θ hl)).sub_const coreShift).sub hv
  let b := deriv edgeTrace L*(L*T)-(-1/L+π*L)*(L*T)-v
  refine ⟨b,hcurve,?_⟩
  have hF' := edgeTrace_radial_bound (ha.distance.trans hd) hR.le
  have hsmall : L^2 ≤ 0.385 := by
    have H := (sq_le_sq₀ hL.le clip_pos.le).mpr hR.le
    rw [clipRadius_sq] at H; exact H.trans (by linarith [radiusSq_bounds.2])
  have hT : |T| ≤ 3 := tan_bound ha ht
  have h1 : |deriv edgeTrace L*(L*T)| ≤ 77*|T| := by
    rw [abs_mul,abs_mul,abs_of_pos hL]
    have H : |deriv edgeTrace L| * L ≤ 77 := by nlinarith only [mul_le_mul_of_nonneg_right hF' hL.le,hsmall]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H (abs_nonneg T)
  have h2 : |(-1/L+π*L)*(L*T)| ≤ 3*|T| := by
    rw [show (-1/L+π*L)*(L*T) = (-1+π*L^2)*T by field_simp [hL.ne'] <;> ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg T)
    apply abs_le.mpr
    have HH := mul_le_mul pi_lt_d2.le hsmall (sq_nonneg L) (by norm_num)
    constructor <;> nlinarith [mul_nonneg pi_pos.le (sq_nonneg L)]
  have hb : |b| ≤ 280 := by
    dsimp only [b]; apply (abs_sub ..).trans
    linarith only [abs_sub (deriv edgeTrace L*(L*T)) ((-1/L+π*L)*(L*T)),h1,h2,hi,hT]
  have hδ := boundaryCorrection_bound ha ht
  have h3 : |2*boundaryCorrection d m w θ*T| ≤ 180 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul hδ hT (abs_nonneg T) (by norm_num)]
  apply (abs_sub ..).trans
  linarith only [hb,h3]

theorem straight_trial_angular_bound {d m w r θ : ℝ} (ha : Admissible d m w) (hw : 0<w)
    (ht : θ ∈ Icc (m-w) (m+w)) (hr : 0<r) (hrL : r≤sectorLength d θ) (hR : sectorLength d θ<clipRadius) :
    |deriv (fun t => trial d m w r t) θ| ≤ 3+6300*r^2 := by
  let L := sectorLength d θ
  let T := tan θ
  let δ := boundaryCorrection d m w θ
  have hL : 0 < L := hr.trans_le hrL
  have hrR : |r| < clipRadius := by rw [abs_of_pos hr]; exact hrL.trans_lt hR
  obtain ⟨v,hv,hvb⟩ := harmonics_curve_slope ha hw (hasDerivAt_const θ r) (hasDerivAt_id θ) hrR
  have hi : |v| ≤ 3 := by
    change |v| ≤ (11*|0|+(6*w/π)*|r| *|1|)/clipRadius at hvb
    simp only [abs_zero,mul_zero,zero_add,abs_one,mul_one,abs_of_pos hr] at hvb
    apply hvb.trans
    apply (div_le_iff₀ clip_pos).mpr
    exact (mul_le_mul (harmonic_width ha).2 (hrL.trans hR.le) hr.le (by norm_num)).trans (by linarith [clip_pos])
  obtain ⟨b,hb,hm⟩ := facetCorrection_slope ha hw ht hR
  have hc := length_slope (d:=d) (sectorLength_bounds ha ht).1
  have hdiv := (hasDerivAt_const θ r).div hc hL.ne'
  have H := (((hv.const_add coreShift).add ((hdiv.pow 2).mul hb)).const_add (singularRadial r))
  have he : deriv (fun t => trial d m w r t) θ = v+r^2/L^2*(b-2*δ*T) := by
    apply H.deriv.trans
    dsimp [L,T,δ]
    field_simp [show sectorLength d θ ≠ 0 from hL.ne'] <;> ring
  have hI := inverse_length ha ht
  have h₁ : 500 ≤ 6300*L^2 := by linarith
  have hn : |r^2/L^2*(b-2*δ*T)| ≤ 6300*r^2 := by
    rw [abs_mul,abs_of_pos (div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hL))]
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hL)]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)]
  rw [he]
  exact (abs_add_le ..).trans (add_le_add hi hn)

theorem circular_trial_radial_bound {r : ℝ} (hr : 0<r) (hR : r<clipRadius) :
    |deriv vertexTrace r| ≤ 21/r+800*r := by
  have hx : |r|≤clipRadius := by rw [abs_of_pos hr]; exact hR.le
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/27) (by norm_num : (1/27:ℝ)<1)).mul_left (1/clipRadius)
  have hs := Summable.of_norm_bounded vertex_majorant_summable (fun k => vertex_term_derivative_bound k hx)
  have hb (k : ℕ) : ‖vertexTermDerivative k r‖ ≤ (1/clipRadius)*(1/27:ℝ)^k := by
    apply (vertex_term_derivative_bound k hx).trans
    rw [pow_succ]
    have H : 0 ≤ (1/27:ℝ)^k/clipRadius := div_nonneg (by positivity) clip_pos.le
    calc
      _ = (26/27)*((1/27:ℝ)^k/clipRadius) := by ring
      _ ≤ 1*((1/27:ℝ)^k/clipRadius) := mul_le_mul_of_nonneg_right (by norm_num) H
      _ = _ := by ring
  have h := hs.hasSum.norm_le_of_bounded hg hb
  rw [← vertexTrace_derivative hr hR,Real.norm_eq_abs] at h
  have hi : 1/clipRadius*(1-(1/27:ℝ))⁻¹ ≤ 2/r := by
    rw [show (1-(1/27:ℝ))⁻¹=27/26 by norm_num]
    have HH := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hr hR.le
    have H : 0≤1/r := by positivity
    simp only [div_eq_mul_inv,one_mul] at HH H ⊢
    linarith
  have ha := abs_le.mp (h.trans hi)
  apply abs_le.mpr
  have hπ := mul_le_mul_of_nonneg_right pi_lt_d2.le hr.le
  have H : 0≤1/r := by positivity
  simp only [div_eq_mul_inv,one_mul] at ha H ⊢
  constructor <;> linarith [ha.1,ha.2,mul_nonneg pi_pos.le hr.le]

end SphericalLogEnergy.Sector
