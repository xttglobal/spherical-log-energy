/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThetaRotation
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
namespace SphericalLogEnergy.Triangular
open Set Filter Topology Complex

theorem analyticAt_logDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (h : f z ≠ 0) :
    AnalyticAt ℂ (logDeriv f) z := hf.deriv.div hf h

private theorem dslope_differentiable {f : ℂ → ℂ} (df : Differentiable ℂ f) (p : ℂ) :
    Differentiable ℂ (dslope f p) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c:=p) univ_mem).mpr df.differentiableOn)

theorem split_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {p z : ℂ}
    (hp : f p = 0) (hz : z ≠ p) (hs : dslope f p z ≠ 0) :
    logDeriv f z = (z-p)⁻¹+logDeriv (dslope f p) z := by
  have he : f = fun w => (w-p)*dslope f p w := by
    funext w
    simpa [smul_eq_mul,hp] using (sub_smul_dslope f p w).symm
  calc
    logDeriv f z = logDeriv (fun w => (w-p)*dslope f p w) z := congrArg (fun g => logDeriv g z) he
    _ = logDeriv (fun w => w-p) z + logDeriv (dslope f p) z :=
      logDeriv_mul z (sub_ne_zero.mpr hz) hs (by fun_prop) (dslope_differentiable hf p z)
    _ = _ := by simp [logDeriv_apply]

theorem split_logDeriv_second {f : ℂ → ℂ} (hf : Differentiable ℂ f) {p z : ℂ}
    (hp : f p = 0) (hz : z ≠ p) (hs : dslope f p z ≠ 0) :
    deriv (logDeriv f) z = -1/(z-p)^2+deriv (logDeriv (dslope f p)) z := by
  have ds := dslope_differentiable hf p
  have he : logDeriv f =ᶠ[𝓝 z] (fun w => (w-p)⁻¹+logDeriv (dslope f p) w) := by
    filter_upwards [isOpen_ne.mem_nhds hz,(ds z).continuousAt.eventually_ne hs] with w hw hn
    exact split_logDeriv hf hp hw hn
  have hd := (analyticAt_logDeriv (Complex.analyticOnNhd_univ_iff_differentiable.mpr ds z (mem_univ _)) hs).differentiableAt
  have hh := (((hasDerivAt_id z).sub_const p).inv (sub_ne_zero.mpr hz)).add hd.hasDerivAt
  rw [he.deriv_eq]
  simpa [Pi.add_def,Pi.inv_def] using hh.deriv

open scoped Classical in
def thetaCorrection (z : ℂ) :=
  if z ∈ lattice then deriv (logDeriv (dslope completedTheta z)) z +
    periods.weierstrassPExcept z z-1/z^2
  else deriv (logDeriv completedTheta) z+periods.weierstrassP z

theorem analyticAt_thetaCorrection (z : ℂ) : AnalyticAt ℂ thetaCorrection z := by
  classical
  by_cases hz : z ∈ lattice
  · have hlat : z ∈ periods.lattice := by rw [← periods_lattice] at hz; exact hz
    have hs : dslope completedTheta z z ≠ 0 := by simpa using completed_simple hz
    have df := dslope_differentiable completed_diff z
    have has := Complex.analyticOnNhd_univ_iff_differentiable.mpr df
    have ha := ((analyticAt_logDeriv (has z (mem_univ _)) hs).deriv.add
      (periods.analyticAt_weierstrassPExcept z)).sub (analyticAt_const (v:=1/z^2))
    apply ha.congr
    filter_upwards [periods.compl_lattice_sdiff_singleton_mem_nhds z,
      (df z).continuousAt.eventually_ne hs] with w hw hn
    change deriv (logDeriv (dslope completedTheta z)) w + periods.weierstrassPExcept z w - 1/z^2 = thetaCorrection w
    by_cases hp : w = z
    · subst w
      simp [thetaCorrection,hz]
    · have hw' : w ∉ periods.lattice := fun h => hw ⟨h,hp⟩
      have hw'' : w ∉ lattice := by rw [← periods_lattice]; exact hw'
      rw [thetaCorrection,if_neg hw'',split_logDeriv_second completed_diff ((completed_zero _).mpr hz) hp hn,
        ← periods.weierstrassPExcept_add ⟨z,hlat⟩]
      ring
  · have hlat : z ∉ periods.lattice := by rw [← periods_lattice] at hz; exact hz
    have hf := Complex.analyticOnNhd_univ_iff_differentiable.mpr completed_diff z (mem_univ _)
    apply ((analyticAt_logDeriv hf ((completed_zero z).not.mpr hz)).deriv.add
      (periods.analyticOnNhd_weierstrassP z hlat)).congr
    filter_upwards [periods.isClosed_lattice.isOpen_compl.mem_nhds hlat] with w hw
    have hw' : w ∉ lattice := by rw [← periods_lattice]; exact hw
    simp [thetaCorrection,hw']

end SphericalLogEnergy.Triangular
