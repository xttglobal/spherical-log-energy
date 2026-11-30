/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceSector
import ClippedCircleCompatibility
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Set Filter Function
open scoped ComplexConjugate Topology

private theorem reflected_twist (k : ℝ) (z : ℂ) :
    ‖twist (Complex.exp ((k:ℂ)*Complex.I*(-conj z)))‖ =
      ‖twist (Complex.exp ((k:ℂ)*Complex.I*z))‖ := by
  have he : (k:ℂ)*Complex.I*(-conj z)=conj ((k:ℂ)*Complex.I*z) := by simp
  rw [he,Complex.exp_conj,twist_conj,Complex.norm_conj]

/-- Reflection across the vertical axis preserves the norm of the full Jacobi
product and the quadratic background separately. -/
theorem thetaPotential_reflect_vertical (z : ℂ) : thetaPotential (-conj z)=thetaPotential z := by
  have hsin : ‖Complex.sin (((π/spacing:ℝ):ℂ)*(-conj z))‖=‖Complex.sin (((π/spacing:ℝ):ℂ)*z)‖ := by
    rw [show ((π/spacing:ℝ):ℂ)*(-conj z)= -conj (((π/spacing:ℝ):ℂ)*z) by simp,Complex.sin_neg,Complex.sin_conj,norm_neg,Complex.norm_conj]
  have hN : ‖thetaRatio (-conj z)‖=‖thetaRatio z‖ := by
    let C := 2*Periodic.qParam 24 tau^2
    let k := 2*π/spacing
    change ‖Complex.sin (((π/spacing:ℝ):ℂ)*(-conj z))*(C*twist (Complex.exp ((k:ℂ)*Complex.I*(-conj z)))*
      twist (Complex.exp ((-(k:ℂ))*Complex.I*(-conj z))))‖=_
    change _=‖Complex.sin (((π/spacing:ℝ):ℂ)*z)*(C*twist (Complex.exp ((k:ℂ)*Complex.I*z))*twist (Complex.exp ((-(k:ℂ))*Complex.I*z)))‖
    have hm := reflected_twist (-k) z
    push_cast at hm
    simp only [norm_mul,hsin,reflected_twist,hm]
  simp only [thetaPotential,hN,Complex.neg_im,Complex.conj_im,neg_neg]

theorem thetaPotential_reflect_edge (x y : ℝ) :
    thetaPotential ⟨inradius-x,y⟩=thetaPotential ⟨inradius+x,y⟩ := by
  let z : ℂ := ⟨inradius+x,y⟩
  have he : (⟨inradius-x,y⟩:ℂ)= -conj z+(spacing:ℂ) := by
    apply Complex.ext <;> simp [z,inradius] <;> ring
  rw [he,thetaPotential_periodic,thetaPotential_reflect_vertical]

theorem reference_edge_deriv_zero (y : ℝ) : deriv (fun x : ℝ => thetaPotential (⟨x,y⟩:ℂ)) inradius=0 := by
  let f := fun x : ℝ => thetaPotential (⟨inradius+x,y⟩:ℂ)
  have he : (fun t => f (-t))=f := funext fun t => by simpa [f,sub_eq_add_neg] using thetaPotential_reflect_edge t y
  have hh := congrArg (fun g : ℝ → ℝ => deriv g 0) he
  change deriv (fun t => f (-t)) 0=deriv f 0 at hh
  rw [deriv_comp_neg,neg_zero] at hh
  have h := deriv_comp_const_add (fun x : ℝ => thetaPotential (⟨x,y⟩:ℂ)) inradius 0
  rw [add_zero] at h
  change deriv f 0=_ at h
  linarith

/-- The true Cartesian normal derivative vanishes on the entire fundamental
edge, at both vertices as well as in its relative interior. -/
theorem reference_edge_normal {y : ℝ} (hy : y∈Icc (-halfEdge) halfEdge) :
    HasDerivAt (fun x : ℝ => thetaPotential (⟨x,y⟩:ℂ)) 0 inradius := by
  let z : ℂ := ⟨inradius,y⟩
  have hd : 0 < inradius := by unfold inradius spacing; positivity
  have hz : z≠0 := fun hh => (ne_of_gt hd) (congrArg Complex.re hh)
  have hr : ‖z‖≤clipRadius := by
    have h₁ : y^2≤halfEdge^2 := by
      have hh := (sq_le_sq₀ (abs_nonneg _) (show 0≤halfEdge by unfold halfEdge clipRadius; positivity)).mpr (abs_le.mpr hy)
      rwa [sq_abs] at hh
    have hsq := Complex.sq_norm z
    change ‖z‖^2=inradius*inradius+y*y at hsq
    have hd2 : inradius^2=3*halfEdge^2 := by rw [inradius_halfEdge,mul_pow,sq_sqrt (by norm_num)]
    unfold halfEdge at hd2 h₁
    nlinarith [norm_nonneg z,show 0<clipRadius by unfold clipRadius radiusSq; positivity]
  have hlat : z∉Triangular.lattice := fun hh => (not_le.mpr (hr.trans_lt clip_below_spacing)) (spacing_le_norm_of_lattice hh hz)
  have hnon : thetaRatio z≠0 := fun hh => hlat ((thetaRatio_zero_iff z).mp hh)
  let g := fun x : ℝ => (⟨x,y⟩:ℂ)
  have hg : Differentiable ℝ g := by
    have he : g = (fun x : ℝ => (x:ℂ)+(y:ℂ)*Complex.I) := funext fun x => by apply Complex.ext <;> simp [g]
    rw [he]
    exact Complex.ofRealCLM.differentiable.add (differentiable_const _)
  have hcomp : DifferentiableAt ℝ thetaRatio (g inradius) := (thetaRatio_differentiable (g inradius)).restrictScalars ℝ
  have htheta : DifferentiableAt ℝ (fun x => thetaRatio (g x)) inradius := hcomp.comp inradius (hg inradius)
  have hf : DifferentiableAt ℝ (fun x : ℝ => thetaPotential (⟨x,y⟩:ℂ)) inradius := by
    have hl : DifferentiableAt ℝ (fun x => log ‖thetaRatio (g x)‖) inradius := (htheta.norm ℝ hnon).log (norm_ne_zero_iff.mpr hnon)
    exact hl.neg.add (differentiableAt_const (π*(y/spacing)^2/tau.im))
  simpa only [reference_edge_deriv_zero] using hf.hasDerivAt

end SphericalLogEnergy.Sector
