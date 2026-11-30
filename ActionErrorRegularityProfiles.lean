/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionErrorRegularityFinite
import InteriorProfiles
import TailRegularity

noncomputable section
namespace SphericalLogEnergy.Sector.ActionError
open Set Real MeasureTheory Filter
open scoped Topology

def omittedR (d m w : ℂ) (u x : ℝ) :=
  omittedRadialProfile (length d m w u) (scale w) u x
def omittedA (d m w : ℂ) (u x : ℝ) :=
  omittedAngularProfile (length d m w u) (scale w) (Complex.tan (m+w*(u:ℂ))) u x
def squareDifference (r a R A : ℂ) := (r+R)^2-r^2+((a+A)^2-a^2)
def density (d m w : ℂ) (u x : ℝ) :=
  let p : Args := (d,m,w,(u:ℂ),(x:ℂ))
  squareDifference (radAt p) (angAt p) (omittedR d m w u x) (omittedA d m w u x)*(x:ℂ)

theorem ray_eq (d m w : ℂ) (u : ℝ) :
    raySeriesError d m w u= -traceCorrection ((length d m w u)^2)*((length d m w u)^2-(π:ℂ)⁻¹)-
      (∫ x in (0:ℝ)..1,density d m w u x)/(2*(π:ℂ)) := rfl

theorem edge_reg {L : ℂ} (h₀ : 0.27≤‖L‖) (h₁ : ‖L‖≤0.631)
    (hs : ‖L^2-((inradius^2:ℝ):ℂ)‖≤0.225) :
    DifferentiableAt ℂ traceCorrection (L^2) ∧ DifferentiableAt ℂ (deriv edgeLogError) (L^2) := by
  let B := {s : ℂ | 0.036<‖s‖ ∧ ‖s‖<0.49 ∧ ‖s-((inradius^2:ℝ):ℂ)‖<0.23}
  have hB : IsOpen B := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
  have hin : L^2∈B := by
    refine ⟨?_,?_,hs.trans_lt (by norm_num)⟩ <;> rw [norm_pow]
    · nlinarith only [(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr h₀]
    · nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr h₁]
  have h : DifferentiableOn ℂ edgeLogError B := fun s hs =>
    (edgeLogError_diff hs.1.le hs.2.1.le hs.2.2.le).differentiableWithinAt
  have ha := h.analyticAt (hB.mem_nhds hin)
  exact ⟨(differentiableAt_const (c:=edgeLogError (radiusSq:ℝ))).sub ha.differentiableAt,ha.deriv.differentiableAt⟩

theorem density_continuousOn {X : Type*} [TopologicalSpace X] {B : Set X}
    {d m w : X → ℂ} {u x : X → ℝ} {d₀ m₀ w₀ : ℝ}
    (hd : ContinuousOn d B) (hm : ContinuousOn m B) (hw : ContinuousOn w B)
    (hu : ContinuousOn u B) (hx : ContinuousOn x B)
    (H : ∀ t∈B,ComplexParameters d₀ m₀ w₀ (d t) (m t) (w t) ∧ u t∈Icc (-1:ℝ) 1 ∧ x t∈Icc (0:ℝ) 1) :
    ContinuousOn (fun t => density (d t) (m t) (w t) (u t) (x t)) B := by
  let θ := fun t => m t+w t*(u t:ℂ)
  let l := fun t => length (d t) (m t) (w t) (u t)
  let a := fun t => scale (w t)
  let T := fun t => Complex.tan (θ t)
  let p := fun t => ((d t,m t,w t,(u t:ℂ),(x t:ℂ)):Args)
  have dom (t) (ht : t∈B) := segment_domain (H t ht).1 (H t ht).2.1
  have disk (t) (ht : t∈B) := interior_parameter_disk (H t ht).1 (H t ht).2.1
  have cθ : ContinuousOn θ B := hm.add (hw.mul (Complex.continuous_ofReal.comp_continuousOn hu))
  have cn := Complex.continuous_cos.comp_continuousOn cθ
  have nn (t) (ht : t∈B) : Complex.cos (θ t)≠0 := by
    intro q; have z := (dom t ht).1.cosine; change 0<(Complex.cos (θ t)).re at z; rw [q] at z; norm_num at z
  have cl : ContinuousOn l B := hd.div cn nn
  have ca : ContinuousOn a B := (continuousOn_const.mul hw).div_const _
  have cT : ContinuousOn T B := (Complex.continuous_sin.comp_continuousOn cθ).div cn nn
  have cp : ContinuousOn p B := hd.prodMk (hm.prodMk (hw.prodMk
    ((Complex.continuous_ofReal.comp_continuousOn hu).prodMk (Complex.continuous_ofReal.comp_continuousOn hx))))
  have e (t) (ht : t∈B) := edge_reg (disk t ht).1 (disk t ht).2.1 (disk t ht).2.2.1
  have ec : ContinuousOn (fun t => traceCorrection ((l t)^2)) B := fun t ht =>
    (e t ht).1.continuousAt.comp_continuousWithinAt (f:=fun v => (l v)^2) ((cl.pow 2) t ht)
  have es : ContinuousOn (fun t => deriv edgeLogError ((l t)^2)) B := fun t ht =>
    (e t ht).2.continuousAt.comp_continuousWithinAt (f:=fun v => (l v)^2) ((cl.pow 2) t ht)
  obtain ⟨tv,tr,ta⟩ := tails_continuousOn cl ca hu hx (fun t ht => ⟨(disk t ht).2.1,(dom t ht).2.2.1,(H t ht).2.2⟩)
  obtain ⟨_,tr₁,ta₁⟩ := tails_continuousOn cl ca hu (x:=fun _ => 1) continuousOn_const
    (fun t ht => ⟨(disk t ht).2.1,(dom t ht).2.2.1,by constructor <;> norm_num⟩)
  have delta : ContinuousOn (fun t => deltaCorrection (l t) (a t) (u t)) B := ec.sub tv
  have angular : ContinuousOn (fun t => angularCorrection (l t) (a t) (T t) (u t)) B := by
    unfold angularCorrection; fun_prop
  have nr : ContinuousOn (fun t => omittedR (d t) (m t) (w t) (u t) (x t)) B :=
    ((continuousOn_const.mul delta).mul (Complex.continuous_ofReal.comp_continuousOn hx)).add tr
  have na : ContinuousOn (fun t => omittedA (d t) (m t) (w t) (u t) (x t)) B :=
    (angular.mul (Complex.continuous_ofReal.comp_continuousOn hx)).add ta
  have fr : ContinuousOn (fun t => radAt (p t)) B := fun t ht =>
    (finite_reg (p t) (dom t ht).1).1.continuousAt.comp_continuousWithinAt (f:=p) (cp t ht)
  have fa : ContinuousOn (fun t => angAt (p t)) B := fun t ht =>
    (finite_reg (p t) (dom t ht).1).2.continuousAt.comp_continuousWithinAt (f:=p) (cp t ht)
  exact (((((fr.add nr).pow 2).sub (fr.pow 2)).add (((fa.add na).pow 2).sub (fa.pow 2))).mul
    (Complex.continuous_ofReal.comp_continuousOn hx))

theorem density_differentiableOn {B : Set ℂ} (hB : IsOpen B) {d m w : ℂ → ℂ} {d₀ m₀ w₀ u x : ℝ}
    (hd : DifferentiableOn ℂ d B) (hm : DifferentiableOn ℂ m B) (hw : DifferentiableOn ℂ w B)
    (H : ∀ t∈B,ComplexParameters d₀ m₀ w₀ (d t) (m t) (w t)) (hu : u∈Icc (-1:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) :
    DifferentiableOn ℂ (fun t => density (d t) (m t) (w t) u x) B := by
  let θ := fun t => m t+w t*(u:ℂ)
  let l := fun t => length (d t) (m t) (w t) u
  let a := fun t => scale (w t)
  let T := fun t => Complex.tan (θ t)
  let p := fun t => ((d t,m t,w t,(u:ℂ),(x:ℂ)):Args)
  have dom (t) (ht : t∈B) := segment_domain (H t ht) hu
  have disk (t) (ht : t∈B) := interior_parameter_disk (H t ht) hu
  have cθ : DifferentiableOn ℂ θ B := hm.add (hw.mul_const _)
  have cn := Complex.differentiable_cos.comp_differentiableOn cθ
  have nn (t) (ht : t∈B) : Complex.cos (θ t)≠0 := by
    intro q; have z := (dom t ht).1.cosine; change 0<(Complex.cos (θ t)).re at z; rw [q] at z; norm_num at z
  have cl : DifferentiableOn ℂ l B := hd.div cn nn
  have ca : DifferentiableOn ℂ a B := (hw.const_mul _).div_const _
  have cT : DifferentiableOn ℂ T B := (Complex.differentiable_sin.comp_differentiableOn cθ).div cn nn
  have cp : DifferentiableOn ℂ p B := hd.prodMk (hm.prodMk (hw.prodMk ((differentiableOn_const (c:=(u:ℂ))).prodMk (differentiableOn_const (c:=(x:ℂ))))))
  have e (t) (ht : t∈B) := edge_reg (disk t ht).1 (disk t ht).2.1 (disk t ht).2.2.1
  have ec : DifferentiableOn ℂ (fun t => traceCorrection ((l t)^2)) B := fun t ht =>
    (e t ht).1.comp_differentiableWithinAt (f:=fun v => (l v)^2) (g:=traceCorrection) t ((cl.pow 2) t ht)
  have es : DifferentiableOn ℂ (fun t => deriv edgeLogError ((l t)^2)) B := fun t ht =>
    (e t ht).2.comp_differentiableWithinAt (f:=fun v => (l v)^2) (g:=deriv edgeLogError) t ((cl.pow 2) t ht)
  have hb (t) (ht : t∈B) : ‖l t‖≤0.631 ∧ ‖a t‖≤2.2 := ⟨(disk t ht).2.1,(dom t ht).2.2.1⟩
  obtain ⟨tv,tr,ta⟩ := tails_differentiableOn hB cl ca hb u hx
  obtain ⟨_,tr₁,ta₁⟩ := tails_differentiableOn hB cl ca hb u (x:=1) (by constructor <;> norm_num)
  have delta : DifferentiableOn ℂ (fun t => deltaCorrection (l t) (a t) u) B := ec.sub tv
  have angular : DifferentiableOn ℂ (fun t => angularCorrection (l t) (a t) (T t) u) B := by
    unfold angularCorrection; fun_prop
  have nr : DifferentiableOn ℂ (fun t => omittedR (d t) (m t) (w t) u x) B := ((delta.const_mul _).mul_const _).add tr
  have na : DifferentiableOn ℂ (fun t => omittedA (d t) (m t) (w t) u x) B := (angular.mul_const _).add ta
  have fr : DifferentiableOn ℂ (fun t => radAt (p t)) B := fun t ht =>
    (finite_reg (p t) (dom t ht).1).1.comp_differentiableWithinAt (f:=p) t (cp t ht)
  have fa : DifferentiableOn ℂ (fun t => angAt (p t)) B := fun t ht =>
    (finite_reg (p t) (dom t ht).1).2.comp_differentiableWithinAt (f:=p) t (cp t ht)
  exact (((((fr.add nr).pow 2).sub (fr.pow 2)).add (((fa.add na).pow 2).sub (fa.pow 2))).mul_const (x:ℂ))

theorem density_bound {d₀ m₀ w₀ u x : ℝ} {d m w : ℂ} (H : ComplexParameters d₀ m₀ w₀ d m w)
    (hu : u∈Icc (-1:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) : ‖density d m w u x‖≤10^8 := by
  let p : Args := (d,m,w,(u:ℂ),(x:ℂ))
  let a := radAt p
  let b := angAt p
  let c := omittedR d m w u x
  let e := omittedA d m w u x
  obtain ⟨hl,hd,hs,hT⟩ := interior_parameter_disk H hu
  obtain ⟨_,he,hA,_⟩ := segment_domain H hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := interior_profile_bounds (u:=u) rfl hl hd hs he hA hT hx
  change ‖a‖≤200*x at h₁; change ‖b‖≤1125*x at h₂
  change ‖c‖≤(3/10^16)*x at h₃; change ‖e‖≤(82/10^17)*x at h₄
  have h₅ : ‖a+c‖≤201 := (norm_add_le ..).trans (by linarith [hx.1,hx.2])
  have h₆ : ‖b+e‖≤1126 := (norm_add_le ..).trans (by linarith [hx.1,hx.2])
  change ‖((a+c)^2-a^2+((b+e)^2-b^2))*(x:ℂ)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  apply (mul_le_of_le_one_right (norm_nonneg _) hx.2).trans
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans
  simp only [norm_pow]
  nlinarith only [(sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr h₅,(sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr h₆,
    (sq_le_sq₀ (norm_nonneg a) (by norm_num : (0:ℝ)≤200)).mpr (by linarith [hx.2]),
    (sq_le_sq₀ (norm_nonneg b) (by norm_num : (0:ℝ)≤1125)).mpr (by linarith [hx.2])]

end SphericalLogEnergy.Sector.ActionError
