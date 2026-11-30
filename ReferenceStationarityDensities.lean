/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityGreen
import ReferenceStationarityRay
import SectorActionNormalization

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

def rayLength (v : Variation) (p : X) := L v p.1 (angle v p.1 p.2.1)
def weight (v : Variation) (p : X) := w v p.1*(rayLength v p^2-1/π)
def jac (v : Variation) (p : X) := w v p.1*rayLength v p*(spatial v p).2.1
def kinetic (v : Variation) (p : X) := radial v (spatial v p)^2+angular v (spatial v p)^2
def frozenKinetic (v : Variation) (p : X) := speedSq (spatial v p).2.1 (spatial v p).2.2
def physicalDensity (v : Variation) (p : X) :=
  w v p.1*primitive (rayLength v p)-weight v p*edgeTrace (rayLength v p)-jac v p*kinetic v p/(2*π)
def frozenDensity (v : Variation) (p : X) :=
  w v p.1*primitive (rayLength v p)-weight v p*potential (rayLength v p) (angle v p.1 p.2.1)
    -jac v p*frozenKinetic v p/(2*π)
def surface (v : Variation) (t u : ℝ) := weight v (t,u,1)*gridDefect v t (u,1)
def frozenAction (v : Variation) (t : ℝ) :=
  ∫ θ in (m v t-w v t)..(m v t+w v t),frozenRay (L v t θ) θ

theorem length_smooth {v : Variation} {p : X} (h : valid v (spatial v p)) :
    ContDiffAt ℝ ⊤ (rayLength v) p := by
  have c : cos (angle v p.1 p.2.1)≠0 := h.2.1
  unfold rayLength L sectorLength angle d m w at *; fun_prop (disch:=assumption)

theorem kinetic_smooth {v : Variation} {p : X} (h : valid v (spatial v p)) :
    ContDiffAt ℝ ⊤ (kinetic v) p ∧ ContDiffAt ℝ ⊤ (frozenKinetic v) p := by
  have path := path_spatial_smooth v (p:=p) h.2.1
  have rd : ContDiffAt ℝ ⊤ (radial v) (spatial v p) :=
    ((regular_smooth h).fderiv_right (m:=⊤) (by simp)).clm_apply contDiffAt_const
  exact ⟨((rd.comp p path).pow 2).add (((angular_smooth h).comp p path).pow 2),
    (speed_smooth (p:=(spatial v p).2) h.2.2.2.2).comp p (f:=fun q => (spatial v q).2) (contDiffAt_snd.comp p path)⟩

theorem jac_smooth {v : Variation} {p : X} (h : valid v (spatial v p)) :
    ContDiffAt ℝ ⊤ (jac v) p := by
  have ww : ContDiffAt ℝ ⊤ (fun q : X => w v q.1) p := by unfold w; fun_prop
  exact (ww.mul (length_smooth h)).mul ((contDiffAt_fst.comp (spatial v p) contDiffAt_snd).comp p
    (path_spatial_smooth v (p:=p) h.2.1))

theorem density_smooth {v : Variation} {p : X} (h : valid v (spatial v p)) :
    ContDiffAt ℝ ⊤ (physicalDensity v) p ∧ ContDiffAt ℝ ⊤ (frozenDensity v) p := by
  have len := length_smooth h
  have lp : 0 < rayLength v p := h.2.2.1
  have ls : rayLength v p < spacing := h.2.2.2.1
  have ww : ContDiffAt ℝ ⊤ (fun q : X => w v q.1) p := by unfold w; fun_prop
  have pb : ContDiffAt ℝ ⊤ primitive (rayLength v p) := by unfold primitive; fun_prop (disch:=exact lp.ne')
  have weight : ContDiffAt ℝ ⊤ (Stationarity.weight v) p :=
    ww.mul ((len.pow 2).sub contDiffAt_const)
  have edge := (edgeTrace_smoothAt lp ls).comp p len
  have angle' : ContDiffAt ℝ ⊤ (fun q : X => angle v q.1 q.2.1) p := by unfold angle m w; fun_prop
  have re := Complex.reCLM.contDiff.contDiffAt.comp p ((polar_field_smooth (θ:=angle v p.1 p.2.1)
    (by rwa [abs_of_pos lp])).comp p (len.prodMk angle'))
  have qr : ContDiffAt ℝ ⊤ singularRadial (rayLength v p) := by unfold singularRadial; fun_prop (disch:=exact lp.ne')
  have pot : ContDiffAt ℝ ⊤ (fun q : X => potential (rayLength v q) (angle v q.1 q.2.1)) p :=
    (((qr.comp p len).add (contDiffAt_const (c:=coreShift))).add re)
  have kn := kinetic_smooth h
  have j := jac_smooth h
  exact ⟨((ww.mul (pb.comp p len)).sub (weight.mul edge)).sub ((j.mul kn.1).div_const _),
    ((ww.mul (pb.comp p len)).sub (weight.mul pot)).sub ((j.mul kn.2).div_const _)⟩

theorem gaps_smooth {v : Variation} {p : X} (h : valid v (spatial v p)) :
    ContDiffAt ℝ ⊤ (fun q => radialGap v (spatial v q)) p ∧
    ContDiffAt ℝ ⊤ (fun q => angularGap v (spatial v q)) p := by
  have path := path_spatial_smooth v (p:=p) h.2.1
  have rd : ContDiffAt ℝ ⊤ (radial v) (spatial v p) :=
    ((regular_smooth h).fderiv_right (m:=⊤) (by simp)).clm_apply contDiffAt_const
  have z := (polar_slope_smooth (θ:=(spatial v p).2.2) h.2.2.2.2).comp p (contDiffAt_snd.comp p path)
  exact ⟨(rd.comp p path).sub (Complex.reCLM.contDiff.contDiffAt.comp p z),
    ((angular_smooth h).comp p path).add (Complex.imCLM.contDiff.contDiffAt.comp p z)⟩

theorem stiffness_smooth {v : Variation} {p : X} (h : valid v (spatial v p)) :
    ContDiffAt ℝ ⊤ (crossDensity v) p ∧ ContDiffAt ℝ ⊤ (gapDensity v) p := by
  have ⟨A,B⟩ := gaps_smooth h
  have path := path_spatial_smooth v (p:=p) h.2.1
  have z := (polar_slope_smooth (θ:=(spatial v p).2.2) h.2.2.2.2).comp p (contDiffAt_snd.comp p path)
  exact ⟨(jac_smooth h).mul (((Complex.reCLM.contDiff.contDiffAt.comp p z).mul A).sub
    ((Complex.imCLM.contDiff.contDiffAt.comp p z).mul B)),(jac_smooth h).mul ((A.pow 2).add (B.pow 2))⟩

theorem regular_derivs {v : Variation} {t r θ : ℝ} (h : valid v (t,r,θ)) :
    deriv (fun s => trialRegular (d v t) (m v t) (w v t) s θ) r=radial v (t,r,θ) ∧
    deriv (fun a => trialRegular (d v t) (m v t) (w v t) r a) θ=r*angular v (t,r,θ) := by
  have openH := (valid_open v).mem_nhds h
  have cr : Continuous (fun s : ℝ => (t,s,θ)) := by fun_prop
  have ca : Continuous (fun a : ℝ => (t,r,a)) := by fun_prop
  constructor
  · apply HasDerivAt.deriv; apply (radial_deriv h).congr_of_eventuallyEq
    filter_upwards [cr.continuousAt.preimage_mem_nhds openH] with s hs
    exact (regular_eq v hs).symm
  · apply HasDerivAt.deriv; apply (angular_deriv h).congr_of_eventuallyEq
    filter_upwards [ca.continuousAt.preimage_mem_nhds openH] with a ha
    exact (regular_eq v ha).symm

theorem density_split (v : Variation) {t : ℝ} (dom : regularDomain v t) {p : ParameterRectangle} (hp : p∈rectangle) :
    physicalDensity v (t,p) = frozenDensity v (t,p)-surface v t p.1-
      (2*crossDensity v (t,p)+gapDensity v (t,p))/(2*π) := by
  let θ := angle v t p.1
  let l := L v t θ
  have top := dom (p.1,1) ⟨hp.1,by constructor <;> norm_num⟩
  have hv : valid v (t,l,θ) := by simpa [grid,spatial,radius,θ,l] using top
  have trace : edgeTrace l=potential l θ+gridDefect v t (p.1,1) := by
    have q := trial_on_facet (m:=m v t) (w:=w v t) (show sectorLength (d v t) θ≠0 from hv.2.2.1.ne')
    change singularRadial l+trialRegular (d v t) (m v t) (w v t) l θ=edgeTrace l at q
    rw [←regular_eq v hv] at q
    simp only [gridDefect,defect,grid,spatial,radius,base,potential,one_mul]
    change edgeTrace l=singularRadial l+coreShift+reField l θ+(regular v (t,l,θ)-(coreShift+reField l θ))
    linarith only [q]
  unfold physicalDensity frozenDensity surface weight rayLength jac kinetic frozenKinetic crossDensity gapDensity radialGap angularGap speedSq
  dsimp only; change edgeTrace (L v t (angle v t p.1))=_ at trace
  rw [trace]
  dsimp only [l,θ,spatial,radius,rayLength]
  ring

end SphericalLogEnergy.Sector.Stationarity
