/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ActionErrorRegularityProfiles
import HolomorphicIntervalIntegral
import ComplexActionError
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace SphericalLogEnergy.Sector
open Set Real Filter MeasureTheory Metric ActionError
open scoped Topology Interval

private theorem density_integrable {d₀ m₀ w₀ u : ℝ} {d m w : ℂ}
    (H : ComplexParameters d₀ m₀ w₀ d m w) (hu : u∈Icc (-1:ℝ) 1) :
    IntervalIntegrable (density d m w u) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact density_continuousOn (d:=fun _ => d) (m:=fun _ => m) (w:=fun _ => w) (u:=fun _ => u) (x:=id)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuous_id.continuousOn
    (fun _ hx => ⟨H,hu,hx⟩)

private theorem trace_term_diff {d m w u : ℂ → ℂ} {t : ℂ} {d₀ m₀ w₀ y : ℝ}
    (hd : DifferentiableAt ℂ d t) (hm : DifferentiableAt ℂ m t) (hw : DifferentiableAt ℂ w t)
    (hu : DifferentiableAt ℂ u t) (H : ComplexParameters d₀ m₀ w₀ (d t) (m t) (w t))
    (eq : u t=(y:ℂ)) (hy : y∈Icc (-1:ℝ) 1) :
    DifferentiableAt ℂ (fun v => -traceCorrection ((length (d v) (m v) (w v) (u v))^2)*
      ((length (d v) (m v) (w v) (u v))^2-(π:ℂ)⁻¹)) t := by
  let l := fun v => length (d v) (m v) (w v) (u v)
  have h₀ := (segment_domain H hy).1.cosine
  rw [←eq] at h₀
  have hn : Complex.cos (m t+w t*u t)≠0 := fun h => by rw [h] at h₀; norm_num at h₀
  have hl : DifferentiableAt ℂ l t := hd.div (Complex.differentiableAt_cos.comp t (hm.add (hw.mul hu))) hn
  obtain ⟨lb,ub,center,_⟩ := interior_parameter_disk H hy
  rw [←eq] at lb ub center
  have he := (edge_reg lb ub center).1
  have hc : DifferentiableAt ℂ (fun v => traceCorrection ((l v)^2)) t :=
    he.comp (f:=fun v => (l v)^2) t (hl.pow 2)
  exact hc.neg.mul ((hl.pow 2).sub_const _)

/-- Continuity of the infinite-profile truncation error in the physical ray
coordinate, including both endpoints, throughout the complex parameter tube. -/
theorem raySeriesError_continuousOn {d₀ m₀ w₀ : ℝ} {d m w : ℂ}
    (H : ComplexParameters d₀ m₀ w₀ d m w) :
    ContinuousOn (raySeriesError d m w) (Icc (-1:ℝ) 1) := by
  have integ : ContinuousOn (fun u => ∫ x in (0:ℝ)..1,density d m w u x) (Icc (-1:ℝ) 1) := by
    intro u hu
    apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound:=fun _ => (10:ℝ)^8)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (intervalIntegrable_iff.mp (density_integrable H hv)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact ae_of_all _ (fun x hx => density_bound H hv (Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using hx)))
    · exact intervalIntegrable_const
    · exact ae_of_all _ (fun x hx => density_continuousOn (d:=fun _ => d) (m:=fun _ => m) (w:=fun _ => w) (u:=id) (x:=fun _ => x)
        continuousOn_const continuousOn_const continuousOn_const continuous_id.continuousOn continuousOn_const
        (fun v hv => ⟨H,hv,Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using hx)⟩) u hu)
  intro u hu
  rw [show raySeriesError d m w=(fun z : ℝ => -traceCorrection ((length d m w z)^2)*((length d m w z)^2-(π:ℂ)⁻¹)-
    (∫ x in (0:ℝ)..1,density d m w z x)/(2*(π:ℂ))) from funext (ray_eq d m w)]
  have dt := trace_term_diff (d:=fun _ => d) (m:=fun _ => m) (w:=fun _ => w) (u:=id) (t:=(u:ℂ))
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id H rfl hu
  exact ((dt.continuousAt.comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt).continuousWithinAt).sub
    ((integ u hu).div_const _)

private theorem interval_holomorphic_on {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ → ℂ} {a b C : ℝ}
    (hi : ∀ t∈U, IntervalIntegrable (f t) volume a b)
    (hd : ∀ x∈uIcc a b, DifferentiableOn ℂ (fun v => f v x) U)
    (hb : ∀ t∈U, ∀ x∈uIcc a b, ‖f t x‖≤C) :
    DifferentiableOn ℂ (fun t => ∫ x in a..b,f t x) U := by
  intro t ht
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU t ht
  apply DifferentiableAt.differentiableWithinAt
  exact holomorphic_interval_integral hr (fun v hv => hi v (hsub hv))
    (fun v hv x hx => (hd x hx).differentiableAt (hU.mem_nhds (hsub hv))) (fun v hv => hb v (hsub hv))

private theorem raySeriesError_holomorphic {U : Set ℂ} (hU : IsOpen U) {d m w : ℂ → ℂ} {d₀ m₀ w₀ u : ℝ}
    (hd : DifferentiableOn ℂ d U) (hm : DifferentiableOn ℂ m U) (hw : DifferentiableOn ℂ w U)
    (H : ∀ t∈U,ComplexParameters d₀ m₀ w₀ (d t) (m t) (w t)) (hu : u∈Icc (-1:ℝ) 1) :
    DifferentiableOn ℂ (fun t => raySeriesError (d t) (m t) (w t) u) U := by
  have hdens := interval_holomorphic_on (a:=(0:ℝ)) (b:=1) (C:=10^8) (f:=fun t x => density (d t) (m t) (w t) u x) hU
    (fun t ht => density_integrable (H t ht) hu)
    (fun x hx => density_differentiableOn hU hd hm hw H hu (by simpa only [uIcc_of_le zero_le_one] using hx))
    (fun t ht x hx => density_bound (H t ht) hu (by simpa only [uIcc_of_le zero_le_one] using hx))
  simp_rw [ray_eq]
  apply DifferentiableOn.sub _ (hdens.div_const _)
  intro t ht
  have h := hU.mem_nhds ht
  exact (trace_term_diff (hd.differentiableAt h) (hm.differentiableAt h) (hw.differentiableAt h)
    (u:=fun _ => (u:ℂ)) (differentiableAt_const _) (H t ht) rfl hu).differentiableWithinAt

/-- The complete error in the straight-sector action is holomorphic along
every holomorphic parameter family contained in the certified complex tube. -/
theorem complexActionError_differentiableOn {U : Set ℂ} (hU : IsOpen U) {d m w : ℂ → ℂ} {d₀ m₀ w₀ : ℝ}
    (hd : DifferentiableOn ℂ d U) (hm : DifferentiableOn ℂ m U) (hw : DifferentiableOn ℂ w U)
    (H : ∀ t∈U,ComplexParameters d₀ m₀ w₀ (d t) (m t) (w t)) :
    DifferentiableOn ℂ (fun t => complexActionError (d t) (m t) (w t)) U := by
  have hI : uIcc (-1:ℝ) 1=Icc (-1:ℝ) 1 := uIcc_of_le (by norm_num)
  have er := interval_holomorphic_on (a:=(-1:ℝ)) (b:=1) (C:=81/10^15) (f:=fun t => raySeriesError (d t) (m t) (w t)) hU
    (fun t ht => (show ContinuousOn _ (uIcc (-1:ℝ) 1) by rw [hI]; exact raySeriesError_continuousOn (H t ht)).intervalIntegrable)
    (fun x hx => raySeriesError_holomorphic hU hd hm hw H (hI ▸ hx))
    (fun t ht x hx => raySeriesError_bound (H t ht) (hI ▸ hx))
  let C := fun (t : ℂ) (x : ℝ) => contourIntegrand (d t) (m t) (w t) (x:ℂ)
  have hc {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : DifferentiableOn ℂ (fun t => C t x) U := by
    intro t ht
    have hh := hU.mem_nhds ht
    exact (contour_differentiableAt (d:=d) (m:=m) (w:=w) (u:=fun _ => (x:ℂ))
      (hd.differentiableAt hh) (hm.differentiableAt hh) (hw.differentiableAt hh) (differentiableAt_const _)
      (segment_domain (H t ht) hx).1).differentiableWithinAt
  have co := interval_holomorphic_on (a:=(-1:ℝ)) (b:=1) (C:=500000) (f:=C) hU (fun t ht => by
    apply ContinuousOn.intervalIntegrable
    rw [hI]; intro x hx
    have h := contour_differentiableAt (d:=fun _ => d t) (m:=fun _ => m t) (w:=fun _ => w t) (u:=id) (z:=(x:ℂ))
      (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id (segment_domain (H t ht) hx).1
    exact (h.continuousAt.comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt).continuousWithinAt)
    (fun x hx => hc (hI ▸ hx)) (fun t ht x hx => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := segment_domain (H t ht) (hI ▸ hx)
      exact contour_core_bound h₁ h₂ h₃ (by norm_num) h₄)
  have nodes : DifferentiableOn ℂ (fun t => ∑ i,(Gauss.weight i:ℂ)*C t (Gauss.node i)) U :=
    DifferentiableOn.fun_sum fun i _ => (hc (Gauss.node_in_unit_interval i)).const_mul _
  exact (hw.mul er).add ((hw.mul co).sub (hw.mul nodes))

end SphericalLogEnergy.Sector
