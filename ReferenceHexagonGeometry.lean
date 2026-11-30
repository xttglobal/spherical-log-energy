/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceHexagonRows
import ReferenceSector
import ThetaRotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
namespace SphericalLogEnergy.Triangular
open Real Set MeasureTheory Metric
open Sector

private theorem a_pos : 0<spacing := by unfold spacing; positivity
private theorem b_pos : 0<tau.im := by change 0<sqrt 3/2; positivity
private theorem root_sq : (sqrt 3)^2=3 := sq_sqrt (by norm_num)

def referenceHexagon := {z : ℂ | |z.re|≤spacing/2 ∧ |z.re+sqrt 3*z.im|≤spacing ∧ |z.re-sqrt 3*z.im|≤spacing}
def hexHalfWidth (y : ℝ) := min (1/2) (1-3*|y|/2)

theorem referenceHexagon_closed : IsClosed referenceHexagon :=
  (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
    ((isClosed_le (Complex.continuous_re.add (continuous_const.mul Complex.continuous_im)).abs continuous_const).inter
     (isClosed_le (Complex.continuous_re.sub (continuous_const.mul Complex.continuous_im)).abs continuous_const))

theorem referenceHexagon_compact : IsCompact referenceHexagon := by
  apply (isCompact_closedBall (0:ℂ) (2*spacing)).of_isClosed_subset referenceHexagon_closed
  intro z hz
  rw [mem_closedBall_zero_iff]
  obtain ⟨hx,hp,hm⟩ := hz
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  have ha : 1≤sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have hv : |sqrt 3*z.im|≤spacing := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hp
    obtain ⟨h₃,h₄⟩ := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hv
  linarith only [hx,hv,show |z.im|≤sqrt 3*|z.im| by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (abs_nonneg z.im),a_pos]

theorem referenceHexagon_rotate (z : ℂ) : tau*z∈referenceHexagon ↔ z∈referenceHexagon := by
  have hx : (tau*z).re=(z.re-sqrt 3*z.im)/2 := by simp [tau,Complex.mul_re]; ring
  have hp : (tau*z).re+sqrt 3*(tau*z).im=2*z.re := by
    simp only [tau,Complex.mul_re,Complex.mul_im]
    nlinarith only [show (sqrt 3)^2*z.re=3*z.re by rw [root_sq]]
  have hm : (tau*z).re-sqrt 3*(tau*z).im= -(z.re+sqrt 3*z.im) := by
    simp only [tau,Complex.mul_re,Complex.mul_im]
    nlinarith only [show (sqrt 3)^2*z.re=3*z.re by rw [root_sq]]
  change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
  rw [hp,hm,hx,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem referencePoint_in_hexagon (x y : ℝ) : referencePoint x y∈referenceHexagon ↔
    y∈Icc (-(2/3:ℝ)) (2/3) ∧ x∈Icc (-(hexHalfWidth y)) (hexHalfWidth y) := by
  have he : sqrt 3*(spacing*tau.im*y)=spacing*(3*y/2) := by
    change sqrt 3*(spacing*(sqrt 3/2)*y)=_
    nlinarith only [show (sqrt 3)^2*spacing*y=3*spacing*y by rw [root_sq]]
  change |spacing*x|≤spacing/2 ∧ |spacing*x+sqrt 3*(spacing*tau.im*y)|≤spacing ∧ |spacing*x-sqrt 3*(spacing*tau.im*y)|≤spacing ↔ _
  rw [he,←mul_add,←mul_sub,abs_mul,abs_mul,abs_mul,abs_of_pos a_pos]
  have h₀ : spacing/2=spacing*(1/2) := by ring
  have cancel (t : ℝ) : spacing*t≤spacing ↔ t≤1 := by
    simpa only [mul_one] using (mul_le_mul_iff_right₀ a_pos (b:=t) (c:=1))
  rw [h₀,mul_le_mul_iff_right₀ a_pos,cancel,cancel]
  change _ ↔ (-(2/3:ℝ)≤y ∧ y≤2/3) ∧ -hexHalfWidth y≤x ∧ x≤hexHalfWidth y
  rw [←abs_le,←abs_le,hexHalfWidth,le_min_iff]
  rcases abs_cases y with ⟨h,hy⟩|⟨h,hy⟩ <;> rw [h] <;> simp only [abs_le] <;>
    constructor <;> intro q <;> (repeat' apply And.intro) <;> grind

theorem referenceHexagon_on_sector {r θ : ℝ} (hr : 0≤r) (ht : θ∈Icc (-(π/6)) (π/6)) :
    polarPoint r θ∈referenceHexagon ↔ r≤sectorLength inradius θ := by
  have hθ := (cos_pos_of_mem_Ioo (show θ∈Ioo (-(π/2)) (π/2) from ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩))
  have htan := Real.strictMonoOn_tan.monotoneOn
  have ht₀ : |tan θ|≤1/sqrt 3 := by
    apply abs_le.mpr
    have h1 := htan (show -(π/6)∈Ioo (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])
      (show θ∈Ioo (-(π/2)) (π/2) by constructor <;> linarith [ht.1,ht.2,pi_pos]) ht.1
    have h2 := htan (show θ∈Ioo (-(π/2)) (π/2) by constructor <;> linarith [ht.1,ht.2,pi_pos])
      (show π/6∈Ioo (-(π/2)) (π/2) by constructor <;> linarith [pi_pos]) ht.2
    simpa only [tan_neg,tan_pi_div_six] using And.intro h1 h2
  have hroot : 0<sqrt 3 := by positivity
  have hs : sqrt 3*|sin θ|≤cos θ := by
    rw [tan_eq_sin_div_cos,abs_div,abs_of_pos hθ] at ht₀
    have hh := (div_le_div_iff₀ hθ hroot).mp ht₀
    linarith only [hh,show sqrt 3*|sin θ|=|sin θ| * sqrt 3 by ring]
  have hform : polarPoint r θ=⟨r*cos θ,r*sin θ⟩ := by
    unfold polarPoint
    rw [Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,
      mul_zero,mul_one,zero_add,add_zero,sub_zero]
  rw [hform]
  change |r*cos θ| ≤ spacing/2 ∧ |r*cos θ+sqrt 3*(r*sin θ)| ≤ spacing ∧
    |r*cos θ-sqrt 3*(r*sin θ)| ≤ spacing ↔ r ≤ inradius/cos θ
  rw [le_div_iff₀ hθ,abs_of_nonneg (mul_nonneg hr hθ.le)]
  have hbound : |sqrt 3*(r*sin θ)|≤r*cos θ := by
    rw [abs_mul,abs_mul,abs_of_pos hroot,abs_of_nonneg hr]
    nlinarith only [mul_le_mul_of_nonneg_left hs hr]
  refine ⟨fun h => h.1,fun h => ⟨h,?_,?_⟩⟩
  · apply (abs_add_le ..).trans; rw [abs_of_nonneg (mul_nonneg hr hθ.le)]; unfold inradius at h; linarith
  · apply (abs_sub ..).trans; rw [abs_of_nonneg (mul_nonneg hr hθ.le)]; unfold inradius at h; linarith

end SphericalLogEnergy.Triangular
