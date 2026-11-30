/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityTrial

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology

def base (p : X) := coreShift+reField p.2.1 p.2.2
def defect (v : Variation) (p : X) := regular v p-base p
def radialGap (v : Variation) (p : X) := radial v p-(polarSlope p.2.1 p.2.2).re
def angularGap (v : Variation) (p : X) := angular v p+(polarSlope p.2.1 p.2.2).im
def grid (v : Variation) (t : ℝ) (p : ParameterRectangle) := spatial v (t,p)
def gridDefect (v : Variation) (t : ℝ) (p : ParameterRectangle) := defect v (grid v t p)
def stream (v : Variation) (t : ℝ) (p : ParameterRectangle) := imField (grid v t p).2.1 (grid v t p).2.2

theorem base_modes (v : Variation) (r θ : ℝ) : regularModes v 0 r θ = reField r θ := by
  simp only [regularModes,angleFactor,mappedAngle,m,w,zero_mul,zero_add,add_zero,sub_zero]
  rw [show 6*(π/6)/π=1 by field_simp [pi_ne_zero],show π*(θ/(π/6))/6=θ by field_simp [pi_ne_zero]]
  ring

theorem correction_base (v : Variation) {θ : ℝ} (ht : θ∈Icc (-(π/6)) (π/6)) : correction v (0,θ)=0 := by
  simp only [correction,path_length_zero,base_modes]
  rw [reference_facet_trace ht]
  unfold reField; ring

theorem defect_base (v : Variation) {θ : ℝ} (ht : θ∈Icc (-(π/6)) (π/6)) (r : ℝ) : defect v (0,r,θ)=0 := by
  simp [defect,regular,base,correction_base v ht,base_modes]

private theorem regular_radial_base {v : Variation} {r θ : ℝ} (h : valid v (0,r,θ)) (ht : θ∈Icc (-(π/6)) (π/6)) :
    radialGap v (0,r,θ)=0 := by
  have h₁ := radial_deriv h
  have h₂ := (polar_re_derivative (hasDerivAt_id r) (hasDerivAt_const r θ) h.2.2.2.2).const_add coreShift
  have eq (s : ℝ) : regular v (0,s,θ)=coreShift+reField s θ := sub_eq_zero.mp (defect_base v ht s)
  have e := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall eq))
  simpa [radialGap] using sub_eq_zero.mpr e

theorem correction_angular_base {v : Variation} {θ : ℝ} (ww : w v 0≠0) (c : cos θ ≠ 0)
    (l0 : 0<L v 0 θ) (ls : L v 0 θ<spacing) (ht : θ∈Icc (-(π/6)) (π/6)) : ds (correction v) (0,θ)=0 := by
  let I := Icc (-(π/6)) (π/6)
  have a := (correction_smooth (p:=(0,θ)) ww c l0 ls).differentiableAt (by simp)
  have b := a.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ (0:ℝ)).prodMk (hasDerivAt_id θ))
  have within : HasDerivWithinAt (fun z => correction v (0,z)) 0 I θ :=
    (hasDerivWithinAt_const θ I (0:ℝ)).congr_of_mem (fun z hz => correction_base v hz) ht
  have ud : UniqueDiffWithinAt ℝ I θ := uniqueDiffOn_Icc (by linarith [pi_pos]) θ ht
  exact (b.hasDerivWithinAt.derivWithin ud).symm.trans (within.derivWithin ud)

theorem gaps_on_base (v : Variation) {p : ParameterRectangle} (hp : p∈rectangle) :
    let q := grid v 0 p
    radialGap v q=0 ∧ angularGap v q=0 ∧ defect v q=0 := by
  have val := path_valid v hp
  have ht := (path_interval v hp).1
  have corr := correction_angular_base val.1 val.2.1 val.2.2.1 val.2.2.2.1 ht
  refine ⟨regular_radial_base val ht,?_,defect_base v ht _⟩
  change -angleFactor v 0*mappedSlope v 0*(polarSlope _ (mappedAngle v 0 _)).im+
    _*ds (correction v) (0,angle v 0 p.1)+(polarSlope _ _).im=0
  change ds (correction v) (0,angle v 0 p.1)=0 at corr
  dsimp only [grid,spatial]
  rw [corr]; simp only [angleFactor,mappedSlope,mappedAngle,w,m,zero_mul,zero_add,add_zero,sub_zero]
  rw [show 6*(π/6)/π=1 by field_simp [pi_ne_zero],show π/(6*(π/6))=1 by field_simp [pi_ne_zero],
    show π*((angle v 0 p.1)/(π/6))/6=angle v 0 p.1 by field_simp [pi_ne_zero]]
  ring

theorem defect_spatial_derivative {v : Variation} {t : ℝ} {r θ : ℝ → ℝ} {z dr dθ : ℝ}
    (hr : HasDerivAt r dr z) (ht : HasDerivAt θ dθ z) (h : valid v (t,r z,θ z)) :
    HasDerivAt (fun u => defect v (t,r u,θ u))
      (dr*radialGap v (t,r z,θ z)+r z*dθ*angularGap v (t,r z,θ z)) z := by
  let p : X := (t,r z,θ z)
  let f := fderiv ℝ (regular v) p
  have rr := radial_deriv h
  have aa := angular_deriv h
  have dir : HasFDerivAt (regular v) f p := (regular_smooth h).differentiableAt (by simp) |>.hasFDerivAt
  have line : HasDerivAt (fun a : ℝ => (t,r z,a)) eθ (θ z) :=
    (hasDerivAt_const (θ z) t).prodMk ((hasDerivAt_const (θ z) (r z)).prodMk (hasDerivAt_id (θ z)))
  have tang := dir.comp_hasDerivAt (θ z) line
  have eh : f eθ = r z*angular v p := tang.unique aa
  have all := dir.comp_hasDerivAt z ((hasDerivAt_const z t).prodMk (hr.prodMk ht))
  have bf := (polar_re_derivative hr ht h.2.2.2.2).const_add coreShift
  apply (all.sub bf).congr_deriv
  change f (0,dr,dθ)-_ = _
  rw [show (0,dr,dθ) = dr • er + dθ • eθ by simp [er,eθ,Prod.smul_def,Prod.mk_add_mk],map_add,map_smul,map_smul,eh]
  change dr*radial v p+dθ*(r z*angular v p)-_ = _
  unfold radialGap angularGap; ring

end SphericalLogEnergy.Sector.Stationarity
