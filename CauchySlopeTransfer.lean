/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceSector
import SectorCover
import EllipseGeometry
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Filter Metric
open scoped Topology

theorem reference_complex_line {d m w x y z : ℝ} (hb : localBox.Contains d m w)
    (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1) {t : ℂ} (ht : ‖t‖≤0.0014) :
    ComplexParameters inradius 0 (π/6) ((d:ℂ)+t*x) ((m:ℂ)+t*y) ((w:ℂ)+t*z) := by
  obtain ⟨hd,hm,hw⟩ := local_contains_reference_neighborhood hb
  have bound (a b c : ℝ) (hab : |a-b|≤0.0005) (hc : |c|≤1) :
      ‖(a:ℂ)+t*c-(b:ℂ)‖ ≤ 0.002 := by
    rw [show (a:ℂ)+t*c-(b:ℂ)=((a-b:ℝ):ℂ)+t*c by push_cast; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [hab,mul_le_mul ht hc (abs_nonneg _) (by norm_num)]
  exact ⟨hexagon_reference_admissible,bound d inradius x hd hx,
    bound m 0 y (by simpa using hm) hy,bound w (π/6) z hw hz⟩

/-- A holomorphic extension of the action difference controls its real second
derivative on a line. The circle lies strictly inside the complex parameter domain. -/
theorem second_real_restriction_bound {F : ℂ → ℂ} {f : ℝ → ℝ} {r R ε : ℝ}
    (hr : 0<r) (hR : r<R) (hd : DifferentiableOn ℂ F (ball 0 R))
    (hb : ∀ z∈sphere 0 r, ‖F z‖≤ε) (he : f=ᶠ[𝓝 0] fun t : ℝ => (F (t:ℂ)).re) :
    ContDiffAt ℝ 2 f 0 ∧ |deriv (deriv f) 0| ≤ 2*ε/r^2 := by
  have h0 : (0:ℂ)∈ball 0 R := mem_ball_self (hr.trans hR)
  have hN := isOpen_ball.mem_nhds h0
  have ha := hd.analyticAt hN
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (F (t:ℂ)).re) 0 := by
    apply ContDiffAt.real_of_complex
    simpa using (ha.contDiffAt (n:=2))
  refine ⟨hc.congr_of_eventuallyEq he,?_⟩
  have hB := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
    (hd.diffContOnCl_ball (closedBall_subset_ball hR)) hb
  have hreal : deriv f=ᶠ[𝓝 0] fun t : ℝ => (deriv F (t:ℂ)).re := by
    have hb' : ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ)∈ball 0 R := by
      apply Complex.continuous_ofReal.continuousAt
      simpa using hN
    filter_upwards [he.deriv,hb'] with t ht hu
    rw [ht]
    exact (hd.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.real_of_complex.deriv
  have hder := ha.deriv.differentiableAt.hasDerivAt
  rw [hreal.deriv_eq]
  have hC : deriv (fun t : ℝ => (deriv F (t:ℂ)).re) 0=(deriv (deriv F) (0:ℂ)).re := by
    simpa using (show HasDerivAt (deriv F) (deriv (deriv F) ((0:ℝ):ℂ)) ((0:ℝ):ℂ) by simpa using hder).real_of_complex.deriv
  rw [hC]
  apply (Complex.abs_re_le_norm _).trans
  have hh : iteratedDeriv 2 F=deriv (deriv F) := by
    rw [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rw [hh] at hB
  norm_num at hB
  exact hB

theorem reference_second_error {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hd : DifferentiableOn ℂ F (ball 0 0.0014))
    (hb : ∀ z∈sphere 0 0.001, ‖F z‖≤19/10^14)
    (he : f=ᶠ[𝓝 0] fun t : ℝ => (F (t:ℂ)).re) :
    ContDiffAt ℝ 2 f 0 ∧ |deriv (deriv f) 0|≤38/10^8 := by
  obtain ⟨hc,h⟩ := second_real_restriction_bound (by norm_num : (0:ℝ)<0.001) (by norm_num) hd hb he
  exact ⟨hc,h.trans (by norm_num)⟩

end SphericalLogEnergy.Sector
