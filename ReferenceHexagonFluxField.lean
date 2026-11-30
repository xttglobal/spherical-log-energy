/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityPath

noncomputable section
namespace SphericalLogEnergy.Sector.ReferenceGreen
open Real Triangular Set Stationarity

def width := π/6
def angleAt (u : ℝ) := width*u
def lengthAt (u : ℝ) := sectorLength inradius (angleAt u)
def radiusAt (p : ParameterRectangle) := p.2*lengthAt p.1
def coordinates (p : ParameterRectangle) := (radiusAt p,angleAt p.1)
def fieldAt (p : ParameterRectangle) := harmonicField (polarPoint (radiusAt p) (angleAt p.1))
def regularAt (p : ParameterRectangle) := coreShift+(fieldAt p).re
def conjugateAt (p : ParameterRectangle) := (fieldAt p).im
def slopeAt (p : ParameterRectangle) := polarSlope (radiusAt p) (angleAt p.1)
def radialMoment (p : ParameterRectangle) := radiusAt p^2/2

theorem bounds {p : ParameterRectangle} (hp : p∈rectangle) :
    angleAt p.1∈Icc (-width) width ∧ 0<cos (angleAt p.1) ∧ 0<lengthAt p.1 ∧
    lengthAt p.1≤clipRadius ∧ |radiusAt p|<spacing := by
  let v : Variation := ⟨0,0,0⟩
  simpa only [angleAt,width,angle,m,w,radiusAt,radius,lengthAt,L,d,zero_mul,zero_add,add_zero]
    using path_interval v hp

theorem radius_smooth {p : ParameterRectangle} (hp : p∈rectangle) : ContDiffAt ℝ ⊤ radiusAt p := by
  have h := (bounds hp).2.1.ne'
  unfold radiusAt lengthAt sectorLength angleAt width at *
  fun_prop (disch:=assumption)

theorem coords_smooth {p : ParameterRectangle} (hp : p∈rectangle) : ContDiffAt ℝ ⊤ coordinates p :=
  (radius_smooth hp).prodMk (by unfold angleAt; fun_prop)

theorem field_smooth {p : ParameterRectangle} (hp : p∈rectangle) : ContDiffAt ℝ ⊤ fieldAt p := by
  change ContDiffAt ℝ ⊤ ((fun q : ParameterRectangle => harmonicField (polarPoint q.1 q.2)) ∘ coordinates) p
  exact (polar_field_smooth (θ:=angleAt p.1) (bounds hp).2.2.2.2).comp p (coords_smooth hp)

theorem regular_smooth {p : ParameterRectangle} (hp : p∈rectangle) : ContDiffAt ℝ ⊤ regularAt p :=
  contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp p (field_smooth hp))

theorem conjugate_smooth {p : ParameterRectangle} (hp : p∈rectangle) : ContDiffAt ℝ ⊤ conjugateAt p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (field_smooth hp)

theorem moment_smooth {p : ParameterRectangle} (hp : p∈rectangle) : ContDiffAt ℝ ⊤ radialMoment p :=
  ((radius_smooth hp).pow 2).div_const 2

theorem angle_deriv (u : ℝ) : HasDerivAt angleAt width u := by
  change HasDerivAt (fun t : ℝ => width*t) width u
  simpa only [mul_one,id_eq] using (hasDerivAt_id u).const_mul width

theorem length_deriv {u : ℝ} (h : cos (angleAt u)≠0) :
    HasDerivAt lengthAt (width*lengthAt u*tan (angleAt u)) u := by
  apply (((hasDerivAt_const u inradius).div ((angle_deriv u).cos) h).congr_deriv)
  dsimp only [lengthAt,sectorLength]
  rw [tan_eq_sin_div_cos]; field_simp [h] <;> ring

theorem along_s {F : ParameterRectangle → ℝ} {p : ParameterRectangle} (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun t => F (p.1,t)) (ds F p) p.2 :=
  h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem along_u {F : ParameterRectangle → ℝ} {p : ParameterRectangle} (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun t => F (t,p.2)) (du F p) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem radius_u {p : ParameterRectangle} (hp : p∈rectangle) :
    HasDerivAt (fun u => radiusAt (u,p.2)) (width*radiusAt p*tan (angleAt p.1)) p.1 := by
  apply ((length_deriv (bounds hp).2.1.ne').const_mul p.2).congr_deriv
  dsimp only [radiusAt]; ring

theorem radius_s (p : ParameterRectangle) :
    HasDerivAt (fun s => radiusAt (p.1,s)) (lengthAt p.1) p.2 := by
  simpa [radiusAt] using (hasDerivAt_id p.2).mul_const (lengthAt p.1)

theorem regular_partials {p : ParameterRectangle} (hp : p∈rectangle) :
    ds regularAt p=lengthAt p.1*(slopeAt p).re ∧
    du regularAt p=width*radiusAt p*(tan (angleAt p.1)*(slopeAt p).re-(slopeAt p).im) := by
  have df := (regular_smooth hp).differentiableAt (by simp)
  have hs := (polar_re_derivative (radius_s p) (hasDerivAt_const p.2 (angleAt p.1)) (bounds hp).2.2.2.2).const_add coreShift
  have hu := (polar_re_derivative (radius_u hp) (angle_deriv p.1) (bounds hp).2.2.2.2).const_add coreShift
  constructor
  · apply (along_s df).unique
    apply hs.congr_deriv; dsimp [slopeAt]; ring
  · apply (along_u df).unique
    apply hu.congr_deriv; dsimp [slopeAt]; ring

theorem conjugate_partials {p : ParameterRectangle} (hp : p∈rectangle) :
    ds conjugateAt p=lengthAt p.1*(slopeAt p).im ∧
    du conjugateAt p=width*radiusAt p*(tan (angleAt p.1)*(slopeAt p).im+(slopeAt p).re) := by
  have df := (conjugate_smooth hp).differentiableAt (by simp)
  have hs := polar_im_derivative (radius_s p) (hasDerivAt_const p.2 (angleAt p.1)) (bounds hp).2.2.2.2
  have hu := polar_im_derivative (radius_u hp) (angle_deriv p.1) (bounds hp).2.2.2.2
  constructor
  · apply (along_s df).unique
    apply hs.congr_deriv; dsimp [slopeAt]; ring
  · apply (along_u df).unique
    apply hu.congr_deriv; dsimp [slopeAt]; ring

theorem moment_partials {p : ParameterRectangle} (hp : p∈rectangle) :
    ds radialMoment p=radiusAt p*lengthAt p.1 ∧
    du radialMoment p=width*(radiusAt p)^2*tan (angleAt p.1) := by
  have df := (moment_smooth hp).differentiableAt (by simp)
  constructor
  · apply (along_s df).unique
    apply (((radius_s p).pow 2).div_const 2).congr_deriv; ring
  · apply (along_u df).unique
    apply (((radius_u hp).pow 2).div_const 2).congr_deriv; ring

end SphericalLogEnergy.Sector.ReferenceGreen
