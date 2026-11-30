/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalJets
import HessianTransfer
import ReferenceHexagonAction
import ReferenceStationarity

noncomputable section
namespace SectorJet
open Smale7 Smale7.C07 SphericalLogEnergy SphericalLogEnergy.Sector Triangular Real Set

private theorem reference_mem : localBox.Contains inradius 0 (π/6) := by
  have hlo : 1.73205 ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have hhi : sqrt 3 ≤ 1.73206 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ha : 1.07456 ≤ sqrt (2/sqrt 3) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hb : sqrt (2/sqrt 3) ≤ 1.07458 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)] at ha hb
  norm_num [localBox,Box.Contains,inradius,spacing] <;> (repeat' constructor) <;>
    linarith [pi_lt_d6,pi_gt_d6]

def rayPoint (x y z t : ℝ) : Parameters3 := ![inradius+t*x,t*y,π/6+t*z]

def rayMargin (x y z t : ℝ) := exactMargin (inradius+t*x) (t*y) (π/6+t*z)

private theorem affine_between {l u p q t : ℝ} (hp : l ≤ p ∧ p ≤ u)
    (hq : l ≤ q ∧ q ≤ u) (ht : t ∈ Icc (0:ℝ) 1) :
    l ≤ p+t*(q-p) ∧ p+t*(q-p) ≤ u := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hq.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hq.2)]

theorem ray_mem {d m w t : ℝ} (h : localBox.Contains d m w) (ht : t ∈ Icc (0:ℝ) 1) :
    let p := rayPoint (d-inradius) m (w-π/6) t
    localBox.Contains (p 0) (p 1) (p 2) := by
  obtain ⟨a,b,c,e,f,g⟩ := h
  obtain ⟨a',b',c',e',f',g'⟩ := reference_mem
  have x := affine_between ⟨a',b'⟩ ⟨a,b⟩ ht
  have y := affine_between ⟨c',e'⟩ ⟨c,e⟩ ht
  have z := affine_between ⟨f',g'⟩ ⟨f,g⟩ ht
  simp only [sub_zero,zero_add] at y
  exact ⟨x.1,x.2,y.1,y.2,z.1,z.2⟩

/-- After the finite matrix and the analytic Hessian error have been bounded,
the reference value and every first variation discharge the endpoint terms. -/
theorem exact_local_quadratic {d m w : ℝ} (hb : localBox.Contains d m w)
    (hfinite : ∀ p : Parameters3, localBox.Contains (p 0) (p 1) (p 2) → LocalFiniteBounds (finiteHessian p))
    (hsmooth : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (rayMargin (d-inradius) m (w-π/6)) t)
    (herror : ∀ t ∈ Ioo (0:ℝ) 1,
      let F := finiteHessian (rayPoint (d-inradius) m (w-π/6) t)
      ∃ H : SphericalLogEnergy.Sector.Symmetric3 ℝ,
        |H.xx-F.xx| ≤ 0.0000005 ∧ |H.yy-F.yy| ≤ 0.0000005 ∧ |H.zz-F.zz| ≤ 0.0000005 ∧
        |H.xy-F.xy| ≤ 0.0000005 ∧ |H.xz-F.xz| ≤ 0.0000005 ∧ |H.yz-F.yz| ≤ 0.0000005 ∧
        deriv (deriv (rayMargin (d-inradius) m (w-π/6))) t = H.eval (d-inradius) m (w-π/6)) :
    0.0018*((d-inradius)^2+m^2+(w-π/6)^2) ≤ exactMargin d m w := by
  have h := reference_segment_lower (f := rayMargin (d-inradius) m (w-π/6)) hsmooth
    (by simpa [rayMargin] using reference_exact_margin)
    (reference_exact_margin_stationary (d-inradius) m (w-π/6)).deriv (x := d-inradius) (y := m) (z := w-π/6)
  have hc := h (by
    intro t ht
    obtain ⟨H,a,b,c,e,f,g,hd⟩ := herror t ht
    exact ⟨H,referenceBounds_of_localFiniteBounds (hfinite _ (ray_mem hb ⟨ht.1.le,ht.2.le⟩)) a b c e f g,hd⟩)
  simpa [rayMargin] using hc

end SectorJet
