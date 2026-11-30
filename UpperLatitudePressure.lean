/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatitudeBlockRotation
import LatitudeCoefficient
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Filter Finset Set
open scoped Topology

/-- The logarithm of the physical stereographic radius in area coordinates. -/
def logLatitude (x : ℝ) := (log x-log (1-x))/2

theorem log_latitudeRadius {x : ℝ} (hx : 0<x) (hx' : x<1) :
    log (latitudeRadius x) = logLatitude x := by
  rw [latitudeRadius,log_div (sqrt_pos.mpr hx).ne' (sqrt_pos.mpr (sub_pos.mpr hx')).ne',
    log_sqrt hx.le,log_sqrt (sub_pos.mpr hx').le,logLatitude]; ring

theorem hasDerivAt_logLatitude {x : ℝ} (hx : 0<x) (hx' : x<1) :
    HasDerivAt logLatitude (1/(2*x*(1-x))) x := by
  have h := ((hasDerivAt_log hx.ne').sub (((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx').ne')).div_const 2
  apply h.congr_deriv
  simp only [id_eq]
  field_simp [hx.ne',(sub_pos.mpr hx').ne']; ring

/-- Two rows at distance k in a run with the same multiplicity n have a
log-radius ratio determined by the triangular aspect ratio at an intermediate latitude. -/
theorem intermediate_row_aspect {x y n N k : ℝ} (hx : 0 < x) (hxy : x<y) (hy : y<1)
    (gap : y-x=k*n/N) :
    ∃ c ∈ Ioo x y, n*(log (latitudeRadius y)-log (latitudeRadius x)) = k*n^2/(2*N*c*(1-c)) := by
  have der (c : ℝ) (h : c ∈ Icc x y) := hasDerivAt_logLatitude (hx.trans_le h.1) (h.2.trans_lt hy)
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope logLatitude (fun c => 1/(2*c*(1-c))) hxy
    (fun c h => (der c h).continuousAt.continuousWithinAt) (fun c h => der c ⟨h.1.le,h.2.le⟩)
  refine ⟨c,hc,?_⟩
  rw [log_latitudeRadius (hx.trans hxy) hy,log_latitudeRadius hx (hxy.trans hy)]
  have val := (eq_div_iff (sub_pos.mpr hxy).ne').mp eq
  rw [←val,gap]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- The factor from a strip with a fixed number of staggered rows is the
Cesàro average of the partial Lambert logarithm sums. This includes every
row separation, with its exact finite multiplicity. -/
theorem staggered_run_limit : Tendsto (fun m : ℕ =>
    (m:ℝ)⁻¹ * ∑ j ∈ range m, ∑ h ∈ range j, log (1-Triangular.nome^(h+1)))
    atTop (𝓝 (∑' h : ℕ, log (1-Triangular.nome^(h+1)))) :=
  Triangular.summable_log_factors.hasSum.tendsto_sum_nat.cesaro

end SphericalLogEnergy.Latitude
