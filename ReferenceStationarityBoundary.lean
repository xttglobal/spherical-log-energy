/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityAction

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology MeasureTheory

def top (p : ℝ × ℝ) : X := (p.1,p.2,1)
def side (u : ℝ) (p : ℝ × ℝ) : X := (p.1,u,p.2)
def defectAt (v : Variation) (q : X) := defect v (spatial v q)
def topWeight (v : Variation) (p : ℝ × ℝ) := weight v (top p)
def topFlux (v : Variation) (p : ℝ × ℝ) := facetStream v p.1 p.2
def sideFlux (v : Variation) (u : ℝ) (p : ℝ × ℝ) := rayStream v p.1 u p.2
def facetTerm (v : Variation) (p : ℝ × ℝ) :=
  defectAt v (top p)*(topWeight v p+topFlux v p/π)
def sideTerm (v : Variation) (u : ℝ) (p : ℝ × ℝ) := defectAt v (side u p)*sideFlux v u p

theorem defectAt_smooth {v : Variation} {p : X} (h : valid v (spatial v p)) :
    ContDiffAt ℝ ⊤ (defectAt v) p :=
  ((regular_smooth h).sub (base_smooth h.2.2.2.2)).comp p (path_spatial_smooth v (p:=p) h.2.1)

theorem top_data {v : Variation} {p : ℝ × ℝ} (h : valid v (spatial v (top p))) :
    ContDiffAt ℝ ⊤ (fun q => defectAt v (top q)) p ∧
    ContDiffAt ℝ ⊤ (topWeight v) p ∧ ContDiffAt ℝ ⊤ (topFlux v) p := by
  have tp : ContDiff ℝ ⊤ top := by unfold top; fun_prop
  have len := (length_smooth h).comp p tp.contDiffAt
  have an : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => angle v q.1 q.2) p := by unfold angle m w; fun_prop
  have ww : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => w v q.1) p := by unfold w; fun_prop
  have ta : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => tan (angle v q.1 q.2)) p := by
    simp only [tan_eq_sin_div_cos]; exact an.sin.div an.cos h.2.1
  have pos : 0 < rayLength v (top p) := h.2.2.1
  have hs : |rayLength v (top p)| < spacing := by rw [abs_of_pos pos]; exact h.2.2.2.1
  have z := (polar_slope_smooth (θ:=angle v p.1 p.2) hs).comp p (len.prodMk an)
  exact ⟨(defectAt_smooth h).comp p tp.contDiffAt,ww.mul ((len.pow 2).sub contDiffAt_const),
    (ww.mul len).mul ((Complex.reCLM.contDiff.contDiffAt.comp p z).add
      (ta.mul (Complex.imCLM.contDiff.contDiffAt.comp p z)))⟩

theorem side_data {v : Variation} {u : ℝ} {p : ℝ × ℝ} (h : valid v (spatial v (side u p))) :
    ContDiffAt ℝ ⊤ (fun q => defectAt v (side u q)) p ∧ ContDiffAt ℝ ⊤ (sideFlux v u) p := by
  have inc : ContDiff ℝ ⊤ (side u) := by unfold side; fun_prop
  have len := (length_smooth h).comp p inc.contDiffAt
  have path := (path_spatial_smooth v (p:=side u p) h.2.1).comp p inc.contDiffAt
  have z := (polar_slope_smooth (θ:=(spatial v (side u p)).2.2) h.2.2.2.2).comp p (contDiffAt_snd.comp p path)
  exact ⟨(defectAt_smooth h).comp p inc.contDiffAt,len.mul (Complex.imCLM.contDiff.contDiffAt.comp p z)⟩

theorem stationary_product {F G : ℝ × ℝ → ℝ} {x : ℝ} (f : ContDiffAt ℝ ⊤ F (0,x))
    (g : ContDiffAt ℝ ⊤ G (0,x)) (zf : F (0,x)=0) (zg : G (0,x)=0) :
    HasDerivAt (fun t => F (t,x)*G (t,x)) 0 0 := by
  apply ((velocity_hasDeriv (f.differentiableAt (by simp))).mul (velocity_hasDeriv (g.differentiableAt (by simp)))).congr_deriv
  rw [zf,zg]; ring

theorem facet_zero (v : Variation) :
    HasDerivAt (fun t => ∫ u in (-1:ℝ)..1,facetTerm v (t,u)) 0 0 := by
  have h (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) := top_data (v:=v) (p:=(0,u)) (path_valid v (p:=(u,1)) ⟨hu,by constructor <;> norm_num⟩)
  apply interval_zero (by norm_num)
  · intro u hu; have ⟨f,g,k⟩ := h u hu
    exact (f.mul (g.add (k.div_const _))).of_le (by simp)
  · intro u hu
    have hp : (u,(1:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
    have ⟨f,g,k⟩ := h u hu
    apply stationary_product f (g.add (k.div_const π)) (gaps_on_base v hp).2.2
    have θ := (path_interval v hp).1
    have ef := (facet_flux_pressure θ).1
    dsimp only at ef
    change w v 0*(L v 0 (angle v 0 u)^2-1/π) + facetStream v 0 u/π=0
    simp only [facetStream,path_length_zero]
    linear_combination (norm := (field_simp [pi_ne_zero] <;> ring)) w v 0/π * ef

theorem side_zero (v : Variation) (u : ℝ) (e : u=1 ∨ u = -1) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..1,sideTerm v u (t,s)) 0 0 := by
  have bound : u∈Icc (-1:ℝ) 1 := by rcases e with h|h <;> rw [h] <;> constructor <;> norm_num
  have h (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := side_data (v:=v) (u:=u) (p:=(0,s)) (path_valid v (p:=(u,s)) ⟨bound,hs⟩)
  apply interval_zero (by norm_num)
  · intro s hs; exact ((h s hs).1.mul (h s hs).2).of_le (by simp)
  · intro s hs
    have hp : (u,s)∈rectangle := ⟨bound,hs⟩
    apply stationary_product (h s hs).1 (h s hs).2 (gaps_on_base v hp).2.2
    have ray : angle v 0 u=π/6 ∨ angle v 0 u= -(π/6) := by rcases e with e|e <;> simp [e,path_angle_zero]
    have n := ray_normal (r:=s*L v 0 (angle v 0 u)) (path_valid v hp).2.2.2.2 ray
    change _*(polarSlope (s*L v 0 (angle v 0 u)) (angle v 0 u)).im=0; rw [n,mul_zero]

theorem gap_zero (v : Variation) :
    HasDerivAt (fun t => rectangleIntegral (fun p => gapDensity v (t,p))) 0 0 := by
  apply rectangle_zero
  · intro p hp; exact (stiffness_smooth (path_valid v hp)).2.of_le (by simp)
  · intro p hp
    have h := path_valid v hp
    have ⟨a,b⟩ := gaps_smooth h
    have ⟨za,zb,_⟩ := gaps_on_base v hp
    have f := velocity_hasDeriv (a.differentiableAt (by simp))
    have g := velocity_hasDeriv (b.differentiableAt (by simp))
    have q := velocity_hasDeriv ((jac_smooth h).differentiableAt (by simp))
    apply (q.mul ((f.pow 2).add (g.pow 2))).congr_deriv
    change _*(radialGap v (grid v 0 p)^2+angularGap v (grid v 0 p)^2)+_ = 0
    simp only [grid] at za zb
    simp [za,zb,grid]

end SphericalLogEnergy.Sector.Stationarity
