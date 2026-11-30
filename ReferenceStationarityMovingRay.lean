/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityRay
import ReferenceStationarityGreen

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

def referenceLength (θ : ℝ) := sectorLength inradius θ
def referenceRay (θ : ℝ) := frozenRay (referenceLength θ) θ
def rayDomain := {θ : ℝ | cos θ ≠ 0 ∧ 0 < referenceLength θ ∧ referenceLength θ < spacing}

theorem rayDomain_open : IsOpen rayDomain := by
  rw [isOpen_iff_mem_nhds]; intro θ h
  obtain ⟨c,l0,ls⟩ := h
  have cc : ContinuousAt referenceLength θ := continuousAt_const.div continuous_cos.continuousAt c
  filter_upwards [continuous_cos.continuousAt.eventually_ne c,continuousAt_const.eventually_lt cc l0,
    cc.eventually_lt continuousAt_const ls] with a h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem rays_mem {θ : ℝ} (ht : θ∈Icc (-(π/6)) (π/6)) : θ∈rayDomain :=
  let f := facet_coordinates ht
  ⟨f.1.ne',f.2.1,f.2.2.1.trans_lt clip_below_spacing⟩

theorem referenceRay_cont {θ : ℝ} (h : θ∈rayDomain) : ContinuousAt referenceRay θ := by
  obtain ⟨c,l0,ls⟩ := h
  have len : ContDiffAt ℝ ⊤ referenceLength θ := by unfold referenceLength sectorLength; fun_prop (disch:=assumption)
  let F := fun p : ℝ × ℝ =>
    let l := referenceLength p.1
    l*(speedSq (p.2*l) p.1*(p.2*l))
  have rep (a : ℝ) : energy (referenceLength a) a = ∫ s in (0:ℝ)..1,F (a,s) := by
    let l := referenceLength a
    have z := intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1) (fun r => speedSq r a*r) l
    simpa only [zero_mul,one_mul,smul_eq_mul,energy,F,intervalIntegral.integral_const_mul] using z.symm
  have cs (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 1 F (θ,s) := by
    have cl := len.comp (θ,s) (f:=Prod.fst) contDiffAt_fst
    have rr : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => p.2*referenceLength p.1) (θ,s) := contDiffAt_snd.mul cl
    have ha : |s*referenceLength θ|<spacing := by
      rw [abs_of_nonneg (mul_nonneg hs.1 l0.le)]
      exact (mul_le_of_le_one_left l0.le hs.2).trans_lt ls
    have sp := (speed_smooth (p:=(s*referenceLength θ,θ)) ha).comp (θ,s) (rr.prodMk contDiffAt_fst)
    exact (cl.mul (sp.mul rr)).of_le (by simp)
  have ct : ContinuousAt (fun a => energy (referenceLength a) a) θ := by
    simp only [rep]; exact (interval_derivative (by norm_num) cs).continuousAt
  have pb : ContinuousAt primitive (referenceLength θ) := by unfold primitive; fun_prop (disch:=exact l0.ne')
  have qr : ContinuousAt singularRadial (referenceLength θ) := by unfold singularRadial; fun_prop (disch:=exact l0.ne')
  have h' : |referenceLength θ|<spacing := by rwa [abs_of_pos l0]
  have z := (polar_field_smooth (θ:=θ) h').comp θ (f:=fun a => (referenceLength a,a)) (len.prodMk contDiffAt_id)
  have rr := Complex.reCLM.continuous.continuousAt.comp z.continuousAt
  have pp : ContinuousAt (fun a => potential (referenceLength a) a) θ :=
    (((qr.comp len.continuousAt).add (continuousAt_const (y:=coreShift))).add rr)
  exact ((pb.comp len.continuousAt).sub (pp.mul ((len.continuousAt.pow 2).sub continuousAt_const))).sub (ct.div_const _)

def interpolant (v : Variation) (p : X) :=
  let θ := angle v p.1 p.2.1
  referenceLength θ + p.2.2*(L v p.1 θ-referenceLength θ)
def force (v : Variation) (p : X) :=
  let θ := angle v p.1 p.2.1
  interpolant v p*pressure (interpolant v p) θ/cos θ

theorem force_smooth {v : Variation} {p : X} (c : cos (angle v p.1 p.2.1)≠0)
    (lo : 0 < interpolant v p) (hi : interpolant v p < spacing) : ContDiffAt ℝ ⊤ (force v) p := by
  have an : ContDiffAt ℝ ⊤ (fun q : X => angle v q.1 q.2.1) p := by unfold angle w m; fun_prop
  have ip : ContDiffAt ℝ ⊤ (interpolant v) p := by
    unfold interpolant referenceLength L sectorLength d
    fun_prop (disch:=assumption)
  have pr := (pressure_smooth (p:=(interpolant v p,angle v p.1 p.2.1)) lo hi).comp p (ip.prodMk an)
  exact (ip.mul pr).div an.cos c

theorem moving_ray_domain (v : Variation) : ∀ᶠ t in 𝓝 0,∀ u∈Icc (-1:ℝ) 1,angle v t u∈rayDomain := by
  let f := fun p : ℝ × ℝ => angle v p.1 p.2
  have c : Continuous f := by unfold f angle m w; fun_prop
  have inc : ({0}:Set ℝ) ×ˢ Icc (-1:ℝ) 1 ⊆ f ⁻¹' rayDomain := by
    rintro ⟨t,u⟩ ⟨ht,hu⟩; obtain rfl : t=0 := ht
    exact rays_mem (path_interval v (p:=(u,0)) ⟨hu,by constructor <;> norm_num⟩).1
  obtain ⟨A,B,oa,_,ta,rb,H⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc (rayDomain_open.preimage c) inc
  filter_upwards [oa.mem_nhds (ta (mem_singleton _))] with t ht u hu
  exact H (show (t,u)∈A ×ˢ B from ⟨ht,rb hu⟩)

theorem force_bounds {v : Variation} {t u s : ℝ} (h : regularDomain v t)
    (ray : angle v t u ∈ rayDomain) (hu : u∈Icc (-1:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    0 < interpolant v (t,u,s) ∧ interpolant v (t,u,s) < spacing := by
  have hh := h (u,s) ⟨hu,hs⟩
  let θ := angle v t u
  have lo : 0 < L v t θ := hh.2.2.1
  have hi : L v t θ < spacing := hh.2.2.2.1
  have a : referenceLength θ ∈ Ioo 0 spacing := ray.2
  have b : L v t θ ∈ Ioo 0 spacing := ⟨lo,hi⟩
  have cv : Convex ℝ (Ioo (0:ℝ) spacing) := convex_Ioo ..
  have between := cv a b (a:=1-s) (b:=s) (sub_nonneg.mpr hs.2) hs.1 (by ring)
  change (1-s)*referenceLength θ+s*L v t θ∈Ioo 0 spacing at between
  change referenceLength θ+s*(L v t θ-referenceLength θ)∈Ioo 0 spacing
  rwa [show referenceLength θ+s*(L v t θ-referenceLength θ)=(1-s)*referenceLength θ+s*L v t θ by ring]

theorem frozen_increment (v : Variation) {t u : ℝ} (h : regularDomain v t)
    (ray : angle v t u ∈ rayDomain) (hu : u∈Icc (-1:ℝ) 1) :
    let θ := angle v t u
    frozenRay (L v t θ) θ = referenceRay θ+t*v.distance*(∫ s in (0:ℝ)..1,force v (t,u,s)) := by
  let θ := angle v t u
  let a := referenceLength θ
  let b := L v t θ
  let k := b-a
  let I := fun s => a+s*k
  have delta : k=t*v.distance/cos θ := by dsimp [k,b,a,L,referenceLength,sectorLength,d]; ring
  have hi (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : 0<I s ∧ I s<spacing :=
    force_bounds h ray hu (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hs)
  have df (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => frozenRay (I x) θ) (t*v.distance*force v (t,u,s)) s := by
    have ds : HasDerivAt I k s := by simpa only [I,id_eq,one_mul] using (((hasDerivAt_id s).mul_const k).const_add a)
    apply ((ray_deriv (hi s hs).1 (hi s hs).2 θ).comp s ds).congr_deriv
    change I s*pressure (I s) θ*k=t*v.distance*(I s*pressure (I s) θ/cos θ)
    rw [delta]; ring
  have f : IntervalIntegrable (fun s => t*v.distance*force v (t,u,s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; intro s hs
    have c := (force_smooth (v:=v) (p:=(t,u,s)) ray.1 (hi s hs).1 (hi s hs).2).continuousAt
    exact (continuousAt_const.mul (c.comp (f:=fun x : ℝ => (t,u,x)) (by fun_prop))).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt df f
  rw [intervalIntegral.integral_const_mul] at e
  simp only [I,zero_mul,one_mul,add_zero,k,add_sub_cancel] at e
  change frozenRay b θ=referenceRay θ+_
  change frozenRay b θ=frozenRay a θ+_
  linarith only [e]

end SphericalLogEnergy.Sector.Stationarity
