/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceSector
import SectorReflection
import SectorEdgeRegularity
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Set Filter Topology Metric

private theorem majorant {b : ℝ} (hb : 0 < b) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ b) :
    ‖complexHarmonicTerm k z‖ ≤ 26*((b/spacing)^6)^(k+1) := by
  let n := 6*(k+1)
  have hs : 0<spacing := by unfold spacing; positivity
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
  have low := latticeHarmonic_bound (k:=n) (by dsimp [n]; omega)
  have rough : |latticeHarmonic n| ≤ 26/spacing^n := low.trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs _) (by simpa using mul_le_mul_of_nonneg_right hn (pow_nonneg hs.le n)))
  simp only [complexHarmonicTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  change |latticeHarmonic n| * ‖z‖^n ≤ _
  apply (mul_le_mul rough (pow_le_pow_left₀ (norm_nonneg z) hz n) (pow_nonneg (norm_nonneg z) _) (by positivity)).trans_eq
  rw [←pow_mul,div_pow]
  dsimp [n]; ring

private theorem geometric_bound {b : ℝ} (hb : 0<b) (h : b<spacing) :
    Summable (fun k : ℕ => 26*((b/spacing)^6)^(k+1)) := by
  have hs : 0<spacing := by unfold spacing; positivity
  have hr := pow_lt_one₀ (div_nonneg hb.le hs.le) ((div_lt_one hs).mpr h) (by decide : (6:ℕ) ≠ 0)
  exact ((summable_nat_add_iff (f:=fun n : ℕ => ((b/spacing)^6)^n) 1).mpr
    (summable_geometric_of_lt_one (by positivity) hr)).mul_left _

theorem stationarity_series_summable {z : ℂ} (hz : ‖z‖ < spacing) : Summable (fun k => complexHarmonicTerm k z) := by
  obtain ⟨b,hb,hs⟩ := exists_between hz
  exact Summable.of_norm_bounded (geometric_bound ((norm_nonneg z).trans_lt hb) hs)
    (fun k => majorant ((norm_nonneg z).trans_lt hb) k hb.le)

theorem stationarity_field_analytic {z : ℂ} (hz : ‖z‖ < spacing) : AnalyticAt ℂ harmonicField z := by
  obtain ⟨b,hb,hs⟩ := exists_between hz
  have bp := (norm_nonneg z).trans_lt hb
  have hf : DifferentiableOn ℂ harmonicField (ball 0 b) :=
    Complex.differentiableOn_tsum_of_summable_norm (geometric_bound bp hs)
      (fun k => (show Differentiable ℂ (complexHarmonicTerm k) by unfold complexHarmonicTerm; fun_prop).differentiableOn)
      isOpen_ball (fun k w hw => majorant bp k (by simpa using (mem_ball_zero_iff.mp hw).le))
  exact hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hb))

theorem stationarity_potential_series {z : ℂ} (hz : ‖z‖ < spacing) (hn : z ≠ 0) :
    thetaPotential z = etaConstant-log ‖z‖+π*‖z‖^2/2+(harmonicField z).re := by
  let ix (k : ℕ) := 6*(k+1)
  have hi : Function.Injective ix := by intro a b h; dsimp [ix] at h; omega
  have ho (n : ℕ) (h : n ∉ Set.range ix) : (harmonicSum n/(n:ℂ)*z^n).re = 0 := by
    by_cases he : n = 0
    · simp [he]
    have hd : ¬ 6 ∣ n := by
      rintro ⟨m,rfl⟩
      exact h ⟨m-1,by dsimp [ix]; omega⟩
    simp [harmonicSum_vanishes hd]
  have hb : z ∈ ball 0 spacing := by simpa [mem_ball_iff_norm] using hz
  have h := ((hi.hasSum_iff ho).mpr (thetaPotential_harmonic_series hb hn)).tsum_eq
  have he (n : ℕ) : harmonicSum n/(n:ℂ) = (latticeHarmonic n:ℂ) := by
    change _ = (((harmonicSum n).re/(n:ℝ):ℝ):ℂ)
    rw [Complex.ofReal_div,Complex.conj_eq_iff_re.mp (harmonicSum_real n),Complex.ofReal_natCast]
  change (∑' k : ℕ, (harmonicSum (ix k)/((ix k):ℂ)*z^(ix k)).re) = _ at h
  simp_rw [he] at h
  rw [harmonicField,Complex.re_tsum (stationarity_series_summable hz)]
  change _ = _+(∑' k : ℕ,((latticeHarmonic (ix k):ℂ)*z^(ix k)).re)
  linarith

theorem stationarity_polar_field {r : ℝ} (hr : |r| < spacing) (t : ℝ) :
    (harmonicField (polarPoint r t)).re = ∑' k : ℕ,
      latticeHarmonic (6*(k+1))*r^(6*(k+1))*cos ((6*(k+1):ℕ)*t) := by
  rw [harmonicField,Complex.re_tsum (stationarity_series_summable (by simpa [polarPoint_norm] using hr))]
  apply tsum_congr
  intro k
  let n := 6*(k+1)
  have hp : (polarPoint r t)^n = (r^n:ℝ)*Complex.exp (((n:ℝ)*t:ℝ)*Complex.I) := by
    unfold polarPoint
    rw [mul_pow,← Complex.exp_nat_mul]; push_cast; ring_nf
  change ((latticeHarmonic n:ℂ)*(polarPoint r t)^n).re = _
  rw [hp,← mul_assoc,← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im,n]

/-- The full angular series is a linear combination of the same holomorphic field on two rays. -/
theorem stationarity_harmonics_polar {r : ℝ} (hr : |r| < spacing) (u w : ℝ) :
    harmonics r u w = (1-(6*w/π)^2)*(harmonicField (polarPoint r (π/6))).re+
      (6*w/π)^2*(harmonicField (polarPoint r (π*u/6))).re := by
  let term (k : ℕ) (t : ℝ) := (complexHarmonicTerm k (polarPoint r t)).re
  have hs (t : ℝ) : Summable (fun k => term k t) :=
    Complex.reCLM.summable (stationarity_series_summable (by simpa only [polarPoint_norm] using hr))
  have hA (t : ℝ) (k : ℕ) : term k t =
      latticeHarmonic (6*(k+1))*r^(6*(k+1))*cos ((6*(k+1):ℕ)*t) := by
    let n := 6*(k+1)
    have hp : (polarPoint r t)^n = (r^n:ℝ)*Complex.exp (((n:ℝ)*t:ℝ)*Complex.I) := by
      unfold polarPoint; rw [mul_pow,← Complex.exp_nat_mul]; push_cast; ring_nf
    change ((latticeHarmonic n:ℂ)*(polarPoint r t)^n).re = _
    rw [hp,← mul_assoc,← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.exp_re]
    simp [Complex.mul_re,Complex.mul_im,n]
  have hf (t : ℝ) : (harmonicField (polarPoint r t)).re = ∑' k,term k t :=
    Complex.re_tsum (stationarity_series_summable (by simpa only [polarPoint_norm] using hr))
  rw [hf,hf,← tsum_mul_left,← tsum_mul_left,← ((hs _).mul_left _).tsum_add ((hs _).mul_left _)]
  apply tsum_congr
  intro k
  rw [hA,hA]
  have e (t : ℝ) : ((6*(k+1):ℕ):ℝ)*(π*t/6) = ((k+1:ℕ):ℝ)*π*t := by push_cast; ring
  have e' : ((6*(k+1):ℕ):ℝ)*(π/6) = ((k+1:ℕ):ℝ)*π := by push_cast; ring
  rw [e,e',cos_nat_mul_pi]
  ring

end SphericalLogEnergy.Sector
