/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityPolar
import ReferenceHexagonNormal

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology

def cartPoint (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
theorem cart_mk (x y : ℝ) : cartPoint x y = (⟨x,y⟩:ℂ) := by apply Complex.ext <;> simp [cartPoint]
theorem cart_norm (x y : ℝ) : ‖cartPoint x y‖^2=x^2+y^2 := by
  rw [cart_mk,Complex.sq_norm,Complex.normSq_apply]; change x*x+y*y=x^2+y^2; ring

def cartX (x y : ℝ) := π*x-x/(x^2+y^2)+(deriv harmonicField (cartPoint x y)).re
def cartY (x y : ℝ) := π*y-y/(x^2+y^2)-(deriv harmonicField (cartPoint x y)).im

theorem cart_potential_deriv {x y : ℝ → ℝ} {t dx dy : ℝ} (hx : HasDerivAt x dx t)
    (hy : HasDerivAt y dy t) (nz : cartPoint (x t) (y t) ≠ 0) (small : ‖cartPoint (x t) (y t)‖<spacing) :
    HasDerivAt (fun v => thetaPotential (cartPoint (x v) (y v)))
      (dx*cartX (x t) (y t)+dy*cartY (x t) (y t)) t := by
  let zz := fun v => cartPoint (x v) (y v)
  have dz : HasDerivAt zz ((dx:ℂ)+(dy:ℂ)*Complex.I) t := hx.ofReal_comp.add (hy.ofReal_comp.mul_const _)
  let b := fun v => (x v)^2+(y v)^2
  have db := (hx.pow 2).add (hy.pow 2)
  have bp : 0<b t := by change 0<(x t)^2+(y t)^2; rw [←cart_norm]; exact sq_pos_of_pos (norm_pos_iff.mpr nz)
  have analytic := (stationarity_field_analytic small).differentiableAt.hasDerivAt.comp t dz
  have vh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t analytic
  have h := ((((hasDerivAt_const t etaConstant).sub ((db.log bp.ne').div_const 2)).add
    ((db.const_mul π).div_const 2)).add vh)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [cartX,cartY,Complex.reCLM_apply,zz,b,Pi.add_apply,Pi.pow_apply]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re]
    change _ = _
    dsimp only [b] at bp
    field_simp [bp.ne'] <;> ring
  · have n := dz.continuousAt.eventually_ne nz
    have sm := dz.continuousAt.norm.eventually_lt continuousAt_const small
    filter_upwards [n,sm] with v nv sv
    rw [stationarity_potential_series sv nv]
    change etaConstant-log ‖zz v‖+π*‖zz v‖^2/2+_ = etaConstant-log (b v)/2+π*(b v)/2+_
    rw [show b v=‖zz v‖^2 from (cart_norm ..).symm,log_pow]; dsimp only [Function.comp_apply,Complex.reCLM_apply]; ring

theorem edgeCartesian {y : ℝ} (h : y∈Icc (-halfEdge) halfEdge) :
    cartX inradius y = 0 ∧ deriv referenceEdge y=cartY inradius y := by
  let z := cartPoint inradius y
  have zz : z=edgeCoordinate y := cart_mk .. 
  have s : ‖z‖<spacing := (zz ▸ edgeCoordinate_norm_le (abs_le.mpr h)).trans_lt clip_below_spacing
  have d0 : 0 < inradius := by unfold inradius spacing; positivity
  have nz : z≠0 := fun eq => (ne_of_gt d0) (by simpa [z,cartPoint] using congrArg Complex.re eq)
  have dx := cart_potential_deriv (hasDerivAt_id inradius) (hasDerivAt_const inradius y) nz s
  have dy := cart_potential_deriv (hasDerivAt_const y inradius) (hasDerivAt_id y) nz s
  constructor
  · have h0 := reference_edge_normal h
    have h' : HasDerivAt (fun x => thetaPotential (⟨x,y⟩:ℂ)) (cartX inradius y) inradius := by
      simpa [cart_mk] using dx
    exact h'.unique h0
  · change deriv (fun x => thetaPotential (⟨inradius,x⟩:ℂ)-vertexValue) y = _
    simpa only [cart_mk,id_eq,one_mul,zero_mul,zero_add,add_zero,sub_zero] using
      (dy.sub_const vertexValue).deriv

theorem facet_coordinates {θ : ℝ} (h : θ∈Icc (-(π/6)) (π/6)) :
    let L := sectorLength inradius θ
    let y := inradius*tan θ
    0<cos θ ∧ 0<L ∧ L≤clipRadius ∧ y∈Icc (-halfEdge) halfEdge ∧
    L*cos θ=inradius ∧ L*sin θ=y ∧ polarPoint L θ = cartPoint inradius y := by
  let L := sectorLength inradius θ
  let y := inradius*tan θ
  have h' : θ∈Icc (0-π/6) (0+π/6) := by simpa using h
  obtain ⟨c,lb,ub⟩ := sectorLength_bounds hexagon_reference_admissible h'
  have d0 : 0 < inradius := by unfold inradius spacing; positivity
  have len : L*cos θ=inradius := div_mul_cancel₀ _ c.ne'
  have sine : L*sin θ=y := by dsimp only [L,y,sectorLength]; rw [tan_eq_sin_div_cos]; ring
  have cp : polarPoint L θ = cartPoint inradius y := by
    rw [cart_mk]
    apply Complex.ext
    · simpa [polarPoint,Complex.mul_re,Complex.exp_re,Complex.mul_im] using len
    · simpa [polarPoint,Complex.mul_im,Complex.exp_im,Complex.mul_re] using sine
  have hs : |sin θ|≤1/2 := by
    have t : |θ|≤π/6 := abs_le.mpr h
    have mono := strictMonoOn_sin.monotoneOn
    have lo := mono (a:=-(π/6)) (b:=θ) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_pos]⟩ h.1
    have hi := mono (a:=θ) (b:=π/6) ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_pos]⟩
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ h.2
    exact abs_le.mpr ⟨by simpa [sin_neg,sin_pi_div_six] using lo,by simpa [sin_pi_div_six] using hi⟩
  have yy : |y|≤halfEdge := by
    rw [←sine,abs_mul,abs_of_pos (d0.trans_le lb),halfEdge]
    linarith [mul_le_mul ub hs (abs_nonneg _) (by unfold clipRadius radiusSq; positivity)]
  exact ⟨c,d0.trans_le lb,ub,abs_le.mp yy,len,sine,cp⟩

/-- Normal flux cancels the boundary term of the regularized action. The
remaining squared speed is precisely the tangential pressure on the edge. -/
theorem facet_flux_pressure {θ : ℝ} (ht : θ∈Icc (-(π/6)) (π/6)) :
    let L := sectorLength inradius θ
    let y := inradius*tan θ
    let Z := polarSlope L θ
    L*(Z.re+tan θ*Z.im) = -(L^2-1/π)*π ∧
    qSlope L^2+2*qSlope L*Z.re+‖deriv harmonicField (polarPoint L θ)‖^2 = (deriv referenceEdge y)^2 := by
  let L := sectorLength inradius θ
  let y := inradius*tan θ
  let A := deriv harmonicField (polarPoint L θ)
  let Z := polarSlope L θ
  obtain ⟨c,l0,lR,hy,hx,hs,hp⟩ := facet_coordinates ht
  change L*cos θ=inradius at hx
  change L*sin θ=y at hs
  change polarPoint L θ=cartPoint inradius y at hp
  change 0<L at l0
  have ⟨normal,tangent⟩ := edgeCartesian hy
  have e : inradius^2+y^2=L^2 := by
    rw [←cart_norm,←hp,polarPoint_norm,sq_abs]
  have nr : qSlope L*cos θ+A.re=0 := by
    change π*inradius-inradius/(inradius^2+y^2)+(deriv harmonicField (cartPoint inradius y)).re=0 at normal
    rw [←hp,e] at normal
    change π*inradius-inradius/L^2+A.re=0 at normal
    have eq : qSlope L*cos θ=π*inradius-inradius/L^2 := by
      rw [←hx,qSlope]; field_simp [l0.ne'] <;> ring
    linarith only [eq,normal]
  have tg : deriv referenceEdge y = qSlope L*sin θ-A.im := by
    change deriv referenceEdge y=π*y-y/(inradius^2+y^2)-(deriv harmonicField (cartPoint inradius y)).im at tangent
    rw [←hp,e] at tangent
    change deriv referenceEdge y=π*y-y/L^2-A.im at tangent
    have eq : qSlope L*sin θ=π*y-y/L^2 := by
      rw [←hs,qSlope]; field_simp [l0.ne'] <;> ring
    linarith only [eq,tangent]
  have zr : Z.re = A.re*cos θ-A.im*sin θ := by rw [show Z=A*direction θ from rfl,Complex.mul_re,(direction_parts _).1,(direction_parts _).2]
  have zi : Z.im = A.re*sin θ+A.im*cos θ := by rw [show Z=A*direction θ from rfl,Complex.mul_im,(direction_parts _).1,(direction_parts _).2] <;> ring
  have circle := sin_sq_add_cos_sq θ
  change L*(Z.re+tan θ*Z.im)= -(L^2-1/π)*π ∧ qSlope L^2+2*qSlope L*Z.re+‖A‖^2=_
  constructor
  · have slope : Z.re+tan θ*Z.im=A.re/cos θ := by
      rw [zr,zi,tan_eq_sin_div_cos]
      field_simp [c.ne']; nlinarith only [congrArg (fun z : ℝ => A.re*z) circle]
    rw [slope,show A.re = -(qSlope L*cos θ) by linarith only [nr],qSlope]
    field_simp [l0.ne',c.ne',pi_ne_zero] <;> ring
  · rw [tg,zr,Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [congrArg (fun z : ℝ => z^2) nr,congrArg (fun z : ℝ => qSlope L^2*z) circle,
      congrArg (fun z : ℝ => 2*qSlope L*cos θ*z) nr]

end SphericalLogEnergy.Sector.Stationarity
