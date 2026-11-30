/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityGradient

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

def regularDomain (v : Variation) (t : ℝ) := ∀ p∈rectangle, valid v (grid v t p)
theorem good_near (v : Variation) : ∀ᶠ t in 𝓝 0, regularDomain v t := by
  let U := interior {p : X | valid v (spatial v p)}
  have inc : ({0}:Set ℝ) ×ˢ rectangle ⊆ U := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    obtain rfl : t=0 := ht
    have h := path_valid v hp
    exact mem_interior_iff_mem_nhds.mpr ((path_spatial_smooth v (p:=(0,p)) h.2.1).continuousAt.preimage_mem_nhds
      ((valid_open v).mem_nhds h))
  obtain ⟨A,B,o,_,z,r,H⟩ := generalized_tube_lemma isCompact_singleton (isCompact_Icc.prod isCompact_Icc) isOpen_interior inc
  filter_upwards [o.mem_nhds (z (mem_singleton _))] with t ht p hp
  have hh : (t,p) ∈ U := H (show (t,p)∈A ×ˢ B from ⟨ht,r hp⟩)
  exact (interior_subset (s:={p : X | valid v (spatial v p)}) hh : (t,p)∈{p : X | valid v (spatial v p)})

theorem grid_smooth {v : Variation} {t : ℝ} {p : ParameterRectangle} (h : valid v (grid v t p)) :
    ContDiffAt ℝ ⊤ (grid v t) p :=
  (path_spatial_smooth v (p:=(t,p)) h.2.1).comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem base_smooth {p : X} (h : |p.2.1|<spacing) : ContDiffAt ℝ ⊤ base p := by
  have hf := (polar_field_smooth (θ:=p.2.2) h).comp p (show ContDiffAt ℝ ⊤ (fun q : X => q.2) p from contDiffAt_snd)
  exact contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp p hf)

theorem gridDefect_smooth {v : Variation} {t : ℝ} {p : ParameterRectangle} (h : valid v (grid v t p)) :
    ContDiffAt ℝ ⊤ (gridDefect v t) p :=
  ((regular_smooth h).sub (base_smooth h.2.2.2.2)).comp p (grid_smooth h)

theorem stream_smooth {v : Variation} {t : ℝ} {p : ParameterRectangle} (h : valid v (grid v t p)) :
    ContDiffAt ℝ ⊤ (stream v t) p := by
  let G := grid v t
  have pair : ContDiffAt ℝ ⊤ (fun q => (G q).2) p := contDiffAt_snd.comp p (grid_smooth h)
  have z := (polar_field_smooth (θ:=(G p).2.2) h.2.2.2.2).comp p pair
  exact Complex.imCLM.contDiff.contDiffAt.comp p z

theorem L_angle {v : Variation} {t θ : ℝ} (hc : cos θ ≠ 0) :
    HasDerivAt (L v t) (L v t θ*tan θ) θ := by
  apply ((hasDerivAt_const θ (d v t)).div (hasDerivAt_cos θ) hc).congr_deriv
  rw [L,sectorLength,tan_eq_sin_div_cos]; field_simp [hc] <;> ring

theorem grid_derivatives {v : Variation} {t u s : ℝ} (h : valid v (grid v t (u,s))) :
    let q := grid v t (u,s)
    let θ := angle v t u
    let l := L v t θ
    let r := s*l
    let a := w v t
    let c := r*tan θ*a
    let A := radialGap v q
    let B := angularGap v q
    let Z := polarSlope r θ
    ds (gridDefect v t) (u,s)=l*A ∧ du (gridDefect v t) (u,s)=c*A+r*a*B ∧
    ds (stream v t) (u,s)=l*Z.im ∧ du (stream v t) (u,s)=c*Z.im+r*a*Z.re := by
  let θ := angle v t u
  let l := L v t θ
  let r := s*l
  let a := w v t
  have hu : HasDerivAt (angle v t) a u := by
    change HasDerivAt (fun x => m v t+a*x) a u
    simpa only [id_eq,mul_one] using (((hasDerivAt_id u).const_mul a).const_add (m v t))
  have ru : HasDerivAt (fun x => s*L v t (angle v t x)) (r*tan θ*a) u := by
    apply (((L_angle (v:=v) (t:=t) h.2.1).comp u hu).const_mul s).congr_deriv
    dsimp [r,l,θ,grid,spatial]; ring
  have rs : HasDerivAt (fun x => x*l) l s := by simpa using (hasDerivAt_id s).mul_const l
  have dg := (gridDefect_smooth h).differentiableAt (by simp)
  have ig := (stream_smooth h).differentiableAt (by simp)
  have Us (F : ParameterRectangle → ℝ) (df : DifferentiableAt ℝ F (u,s)) :
      HasDerivAt (fun x => F (u,x)) (ds F (u,s)) s :=
    df.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
  have Uu (F : ParameterRectangle → ℝ) (df : DifferentiableAt ℝ F (u,s)) :
      HasDerivAt (fun x => F (x,s)) (du F (u,s)) u := velocity_hasDeriv df
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [mul_zero,zero_mul,add_zero,l,θ,grid,spatial,radius] using
      (Us _ dg).unique (defect_spatial_derivative rs (hasDerivAt_const s θ) h)
  · exact (Uu _ dg).unique (defect_spatial_derivative ru hu h)
  · simpa only [mul_zero,zero_mul,add_zero,l,θ,grid,spatial,radius] using
      (Us _ ig).unique (polar_im_derivative rs (hasDerivAt_const s θ) h.2.2.2.2)
  · exact (Uu _ ig).unique (polar_im_derivative ru hu h.2.2.2.2)

def crossDensity (v : Variation) (p : X) :=
  let θ := angle v p.1 p.2.1
  let q := spatial v p
  let Z := polarSlope q.2.1 θ
  w v p.1*L v p.1 θ*q.2.1*(Z.re*radialGap v q-Z.im*angularGap v q)

def gapDensity (v : Variation) (p : X) :=
  let θ := angle v p.1 p.2.1
  let q := spatial v p
  w v p.1*L v p.1 θ*q.2.1*(radialGap v q^2+angularGap v q^2)

def facetStream (v : Variation) (t u : ℝ) :=
  let θ := angle v t u
  let l := L v t θ
  let Z := polarSlope l θ
  w v t*l*(Z.re+tan θ*Z.im)
def rayStream (v : Variation) (t u s : ℝ) :=
  let θ := angle v t u
  let l := L v t θ
  l*(polarSlope (s*l) θ).im

theorem cross_boundary (v : Variation) {t : ℝ} (domain : regularDomain v t) :
    rectangleIntegral (fun p => crossDensity v (t,p)) =
    (∫ u in (-1:ℝ)..1,gridDefect v t (u,1)*facetStream v t u) -
    ∫ s in (0:ℝ)..1,(gridDefect v t (1,s)*rayStream v t 1 s -
      gridDefect v t (-1,s)*rayStream v t (-1) s) := by
  have h := rectangle_green (gridDefect v t) (stream v t) (fun p hp => gridDefect_smooth (domain p hp))
    (fun p hp => stream_smooth (domain p hp))
  refine (rect_congr (G:=fun p => ds (gridDefect v t) p*du (stream v t) p-du (gridDefect v t) p*ds (stream v t) p) ?_).trans (h.trans ?_)
  · rintro ⟨u,s⟩ hp
    obtain ⟨e₁,e₂,e₃,e₄⟩ := grid_derivatives (domain (u,s) hp)
    rw [e₁,e₂,e₃,e₄]; unfold crossDensity grid spatial radius; ring
  · congr 1
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
      have top := (grid_derivatives (domain (u,1) ⟨hu,by constructor <;> norm_num⟩)).2.2.2
      have bot := (grid_derivatives (domain (u,0) ⟨hu,by constructor <;> norm_num⟩)).2.2.2
      dsimp only
      rw [top,bot]; simp only [one_mul,zero_mul,mul_zero,zero_add,sub_zero]
      unfold facetStream; ring
    · apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
      have e₁ := (grid_derivatives (domain (1,s) ⟨by constructor <;> norm_num,hs⟩)).2.2.1
      have e₂ := (grid_derivatives (domain (-1,s) ⟨by constructor <;> norm_num,hs⟩)).2.2.1
      dsimp only
      rw [e₁,e₂]; rfl

end SphericalLogEnergy.Sector.Stationarity
