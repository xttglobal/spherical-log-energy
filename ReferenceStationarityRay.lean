/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityPressure
import ReferenceStationarityPath
import ReferenceStationarityIntegrals

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

def primitive (l : ℝ) := π*l^4/8-l^2/2+log l/(2*π)
def potential (l θ : ℝ) := singularRadial l+coreShift+reField l θ
def speedSq (r θ : ℝ) := (polarSlope r θ).re^2+(polarSlope r θ).im^2
def energy (l θ : ℝ) := ∫ r in (0:ℝ)..l,speedSq r θ*r
def frozenRay (l θ : ℝ) := primitive l-potential l θ*(l^2-1/π)-energy l θ/(2*π)
def pressure (l θ : ℝ) :=
  -2*potential l θ-(qSlope l^2+2*qSlope l*(polarSlope l θ).re+speedSq l θ)/(2*π)

theorem speed_norm (r θ : ℝ) : speedSq r θ = ‖deriv harmonicField (polarPoint r θ)‖^2 := by
  have h : ‖polarSlope r θ‖=‖deriv harmonicField (polarPoint r θ)‖ := by
    rw [polarSlope,norm_mul,direction,Complex.norm_exp_ofReal_mul_I,mul_one]
  rw [←h,Complex.sq_norm,Complex.normSq_apply]; unfold speedSq; ring

theorem speed_smooth {p : ℝ × ℝ} (hs : |p.1| < spacing) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => speedSq q.1 q.2) p := by
  have z := polar_slope_smooth (θ:=p.2) hs
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p z).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p z).pow 2)

theorem pressure_smooth {p : ℝ × ℝ} (h : 0 < p.1) (hs : p.1 < spacing) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => pressure q.1 q.2) p := by
  have ha : |p.1| < spacing := by rwa [abs_of_pos h]
  have re := Complex.reCLM.contDiff.contDiffAt.comp p (polar_field_smooth (θ:=p.2) ha)
  have z := Complex.reCLM.contDiff.contDiffAt.comp p (polar_slope_smooth (θ:=p.2) ha)
  have sq := speed_smooth (p:=p) ha
  have cz : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => (polarSlope q.1 q.2).re) p := z
  have cr : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => reField q.1 q.2) p := re
  unfold pressure potential singularRadial qSlope
  fun_prop (disch:=exact h.ne')

theorem speed_continuous (θ : ℝ) {r : ℝ} (hs : |r| < spacing) :
    ContinuousAt (fun r => speedSq r θ*r) r :=
  ((speed_smooth (p:=(r,θ)) hs).continuousAt.comp (f:=fun x : ℝ => (x,θ)) (show ContinuousAt (fun x : ℝ => (x,θ)) r from continuousAt_id.prodMk continuousAt_const)).mul continuousAt_id

theorem energy_deriv {l : ℝ} (hl : 0 < l) (hs : l < spacing) (θ : ℝ) :
    HasDerivAt (fun l => energy l θ) (speedSq l θ*l) l := by
  let U := {r : ℝ | |r| < spacing}
  have op : IsOpen U := isOpen_lt continuous_abs continuous_const
  have mem : l ∈ U := by change |l| < spacing; rwa [abs_of_pos hl]
  have c (r : ℝ) (h : r∈U) := speed_continuous θ h
  apply intervalIntegral.integral_hasDerivAt_right _ (ContinuousAt.stronglyMeasurableAtFilter op c l mem) (c l mem)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hl.le]
  intro r hr; exact (c r (by change |r|<spacing; rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt hs)).continuousWithinAt

theorem ray_deriv {l : ℝ} (hl : 0 < l) (hs : l < spacing) (θ : ℝ) :
    HasDerivAt (fun l => frozenRay l θ) (l*pressure l θ) l := by
  have pb : HasDerivAt primitive (l*qSlope l^2/(2*π)) l := by
    apply (((((hasDerivAt_pow 4 l).const_mul π).div_const 8).sub
      ((hasDerivAt_pow 2 l).div_const 2)).add ((hasDerivAt_log hl.ne').div_const (2*π))).congr_deriv
    dsimp only [qSlope]; field_simp [hl.ne',pi_ne_zero] <;> ring
  have pf := polar_re_derivative (hasDerivAt_id l) (hasDerivAt_const l θ) (by rwa [id_eq,abs_of_pos hl])
  have zp : HasDerivAt (fun l => potential l θ) (qSlope l+(polarSlope l θ).re) l := by
    simpa only [potential,Pi.add_def,id_eq,mul_zero,zero_mul,one_mul,sub_zero] using (((radial_q_deriv hl.ne').add_const coreShift).add pf)
  have d := (pb.sub (zp.mul ((hasDerivAt_pow 2 l).sub_const (1/π)))).sub ((energy_deriv hl hs θ).div_const (2*π))
  apply d.congr_deriv
  unfold pressure qSlope
  field_simp [pi_ne_zero,hl.ne'] <;> ring

theorem facet_pressure {θ : ℝ} (ht : θ∈Icc (-(π/6)) (π/6)) :
    pressure (sectorLength inradius θ) θ = edgeLoad (inradius*tan θ) := by
  let l := sectorLength inradius θ
  let y := inradius*tan θ
  obtain ⟨_,l0,lR,_,_,_,coord⟩ := facet_coordinates ht
  have val : potential l θ=referenceEdge y := by
    change singularRadial l+coreShift+(harmonicField (polarPoint l θ)).re=_
    rw [←polar_potential l0 lR,coord,cart_mk]; rfl
  change -2*potential l θ-(qSlope l^2+2*qSlope l*(polarSlope l θ).re+speedSq l θ)/(2*π)=_
  rw [val,speed_norm,(facet_flux_pressure ht).2]; rfl

theorem ray_field_even {r : ℝ} (h : |r|<spacing) (θ : ℝ) : reField r (-θ)=reField r θ := by
  unfold reField; rw [stationarity_polar_field h,stationarity_polar_field h]
  apply tsum_congr; intro k; rw [mul_neg,cos_neg]

theorem radial_slope_even {r : ℝ} (h : |r|<spacing) (θ : ℝ) :
    (polarSlope r (-θ)).re=(polarSlope r θ).re := by
  have e : (fun v => reField v (-θ)) =ᶠ[𝓝 r] (fun v => reField v θ) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const h] with v hv
    exact ray_field_even hv θ
  have hd (t : ℝ) : HasDerivAt (fun v => reField v t) (polarSlope r t).re r := by
    simpa only [id_eq,one_mul,mul_zero,zero_mul,sub_zero] using
      polar_re_derivative (hasDerivAt_id r) (hasDerivAt_const r t) h
  exact (hd (-θ)).unique ((hd θ).congr_of_eventuallyEq e)

theorem endpoint_ray {θ : ℝ} (ray : θ=π/6 ∨ θ=-(π/6)) :
    frozenRay (sectorLength inradius θ) θ = (diskAction-circularLoss)/(2*π) := by
  have c : cos θ = cos (π/6) := by rcases ray with h|h <;> simp [h]
  have n : cos (π/6) ≠ 0 := by rw [cos_pi_div_six]; positivity
  have len : sectorLength inradius θ = clipRadius := by
    rw [sectorLength,c,div_eq_iff n,reference_facet_distance]
  have clip : 0 < clipRadius := by unfold clipRadius radiusSq; positivity
  have val : potential clipRadius θ = 0 := by
    have ht : θ∈Icc (-(π/6)) (π/6) := by rcases ray with h|h <;> subst θ <;> constructor <;> linarith [pi_pos]
    have e := reference_facet_trace ht
    dsimp only at e; rw [len,edgeTrace_clip] at e
    exact e.symm
  have energyEq : energy clipRadius θ = circularLoss := by
    apply intervalIntegral.integral_congr; intro r hr
    rw [uIcc_of_le clip.le] at hr
    by_cases hz : r=0
    · simp [hz]
    have hp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
    have hs := hr.2.trans_lt clip_below_spacing
    have ha : |r|<spacing := by rwa [abs_of_pos hp]
    have realEq : (polarSlope r θ).re = (polarSlope r (π/6)).re := by
      rcases ray with h|h <;> rw [h]; exact radial_slope_even ha _
    change ((polarSlope r θ).re^2+(polarSlope r θ).im^2)*r=(deriv vertexTrace r+1/r-π*r)^2*r
    rw [ray_normal ha ray,realEq,vertex_slope hp hs,qSlope]; ring
  rw [len,frozenRay,val,energyEq,diskAction,primitive]
  field_simp [pi_ne_zero] <;> ring

end SphericalLogEnergy.Sector.Stationarity
