/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityPolar
import ReferenceStationarityRectangle
import ClippedCircleCompatibility

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology

structure Variation where
  distance : ℝ
  midpoint : ℝ
  width : ℝ

abbrev X := ℝ × ℝ × ℝ
def d (v : Variation) (t : ℝ) := inradius+t*v.distance
def m (v : Variation) (t : ℝ) := t*v.midpoint
def w (v : Variation) (t : ℝ) := π/6+t*v.width
def angle (v : Variation) (t u : ℝ) := m v t+w v t*u
def L (v : Variation) (t θ : ℝ) := sectorLength (d v t) θ
def radius (v : Variation) (p : X) := p.2.2*L v p.1 (angle v p.1 p.2.1)
def spatial (v : Variation) (p : X) : X := (p.1,radius v p,angle v p.1 p.2.1)
def angleSpeed (v : Variation) (u : ℝ) := v.midpoint+v.width*u

theorem path_angle_zero (v : Variation) (u : ℝ) : angle v 0 u=(π/6)*u := by simp [angle,w,m]
theorem path_length_zero (v : Variation) (θ : ℝ) : L v 0 θ=sectorLength inradius θ := by simp [L,d]

theorem path_interval (v : Variation) {p : ParameterRectangle} (hp : p∈rectangle) :
    let θ := angle v 0 p.1
    let l := L v 0 θ
    θ∈Icc (-(π/6)) (π/6) ∧ 0<cos θ ∧ 0<l ∧ l≤clipRadius ∧
      |radius v (0,p)|<spacing := by
  let θ := angle v 0 p.1
  have h : θ∈Icc (-(π/6)) (π/6) := by
    dsimp only [θ]; rw [path_angle_zero]; have hp1 := hp.1
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp1.1 (by positivity : 0≤π/6),
      mul_le_mul_of_nonneg_left hp1.2 (by positivity : 0≤π/6)]
  have ha : θ∈Icc (0-π/6) (0+π/6) := by simpa using h
  obtain ⟨c,low,up⟩ := sectorLength_bounds hexagon_reference_admissible ha
  have dl := (show (0:ℝ) < inradius by unfold inradius spacing; positivity).trans_le low
  refine ⟨h,c,by rwa [path_length_zero],by rwa [path_length_zero],?_⟩
  change |p.2*L v 0 θ| < spacing
  rw [path_length_zero,abs_of_nonneg (mul_nonneg hp.2.1 dl.le)]
  exact ((mul_le_of_le_one_left dl.le hp.2.2).trans up).trans_lt clip_below_spacing

theorem path_spatial_smooth (v : Variation) {p : X} (c : cos (angle v p.1 p.2.1)≠0) :
    ContDiffAt ℝ ⊤ (spatial v) p := by
  unfold spatial radius L sectorLength angle d m w at *
  fun_prop (disch:=assumption)

theorem polar_point_smooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => polarPoint p.1 p.2) :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)

theorem polar_field_smooth {r θ : ℝ} (h : |r|<spacing) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => harmonicField (polarPoint p.1 p.2)) (r,θ) := by
  have ha := stationarity_field_analytic (z:=polarPoint r θ) (by rwa [polarPoint_norm])
  exact (ha.contDiffAt (n:=⊤) |>.restrict_scalars ℝ).comp (r,θ) polar_point_smooth.contDiffAt

theorem polar_slope_smooth {r θ : ℝ} (h : |r|<spacing) :
    ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => polarSlope p.1 p.2) (r,θ) := by
  have ha := stationarity_field_analytic (z:=polarPoint r θ) (by rwa [polarPoint_norm])
  unfold polarSlope direction
  apply ContDiffAt.mul
  · exact (ha.deriv.contDiffAt (n:=⊤) |>.restrict_scalars ℝ).comp (r,θ) polar_point_smooth.contDiffAt
  · exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp.contDiffAt

end SphericalLogEnergy.Sector.Stationarity
