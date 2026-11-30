/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CauchySlopeTransfer

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Metric Filter
open scoped Topology

def directionMax (x y z : ℝ) := max |x| (max |y| |z|)

theorem reference_line_error_of_extension {f : ℝ → ℝ → ℝ → ℝ} {F : ℂ → ℂ → ℂ → ℂ}
    (hEstimate : ∀ d m w,ComplexParameters inradius 0 (π/6) d m w → ‖F d m w‖≤19/10^14)
    (hHol : ∀ {d m w : ℂ → ℂ} {U : Set ℂ}, IsOpen U → DifferentiableOn ℂ d U →
      DifferentiableOn ℂ m U → DifferentiableOn ℂ w U →
      (∀ t∈U,ComplexParameters inradius 0 (π/6) (d t) (m t) (w t)) →
      DifferentiableOn ℂ (fun t => F (d t) (m t) (w t)) U)
    (hReal : ∀ d m w : ℝ,ComplexParameters inradius 0 (π/6) d m w → 0≤w → (f d m w:ℂ)=F d m w)
    {d m w : ℝ} (hb : localBox.Contains d m w) (x y z : ℝ) :
    let g := fun t : ℝ => f (d+t*x) (m+t*y) (w+t*z)
    ContDiffAt ℝ 2 g 0 ∧ |deriv (deriv g) 0|≤(38/10^8)*directionMax x y z^2 := by
  let M := directionMax x y z
  have hx : |x|≤M := le_max_left ..
  have hy : |y|≤M := (le_max_left ..).trans (le_max_right ..)
  have hz : |z|≤M := (le_max_right ..).trans (le_max_right ..)
  have hM : 0≤M := (abs_nonneg _).trans hx
  by_cases hn : M=0
  · have h₁ := abs_nonpos_iff.mp (hx.trans_eq hn)
    have h₂ := abs_nonpos_iff.mp (hy.trans_eq hn)
    have h₃ := abs_nonpos_iff.mp (hz.trans_eq hn)
    subst x; subst y; subst z
    simp [directionMax,contDiffAt_const]
  have hpos := lt_of_le_of_ne hM (Ne.symm hn)
  let r := (0.001:ℝ)/M
  let R := (0.0014:ℝ)/M
  let D (t : ℂ) := (d:ℂ)+t*(x:ℂ)
  let N (t : ℂ) := (m:ℂ)+t*(y:ℂ)
  let W (t : ℂ) := (w:ℂ)+t*(z:ℂ)
  let G (t : ℂ) := F (D t) (N t) (W t)
  have hr : 0<r := div_pos (by norm_num) hpos
  have hR : r<R := (div_lt_div_iff_of_pos_right hpos).mpr (by norm_num)
  obtain ⟨hd,hm,hw⟩ := local_contains_reference_neighborhood hb
  have line (t : ℂ) (ht : t∈ball (0:ℂ) R) :
      ComplexParameters inradius 0 (π/6) (D t) (N t) (W t) := by
    have hnorm : ‖t‖≤0.0014/M := (show ‖t‖<R by simpa [mem_ball] using ht).le
    have hbound (a b v : ℝ) (ha : |a-b|≤0.0005) (hv : |v|≤M) :
        ‖(a:ℂ)+t*(v:ℂ)-(b:ℂ)‖≤0.002 := by
      rw [show (a:ℂ)+t*(v:ℂ)-(b:ℂ)=((a-b:ℝ):ℂ)+t*v by push_cast; ring]
      apply (norm_add_le ..).trans
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      have H := mul_le_mul hnorm hv (abs_nonneg _) (div_nonneg (by norm_num) hM)
      rw [div_mul_cancel₀ _ hn] at H
      linarith only [ha,H]
    exact ⟨hexagon_reference_admissible,hbound d inradius x hd hx,
      hbound m 0 y (by simpa using hm) hy,hbound w (π/6) z hw hz⟩
  have hGD : DifferentiableOn ℂ G (ball 0 R) :=
    hHol isOpen_ball (by dsimp [D]; fun_prop) (by dsimp [N]; fun_prop) (by dsimp [W]; fun_prop) line
  have hBall : ∀ᶠ t : ℝ in 𝓝 0,(t:ℂ)∈ball 0 R := by
    apply Complex.continuous_ofReal.continuousAt
    simpa using (ball_mem_nhds (0:ℂ) (hr.trans hR))
  have hwpos : 0<w := by obtain ⟨_,_,_,_,h,_⟩ := hb; norm_num [localBox] at h; linarith
  have hWidth : ∀ᶠ t : ℝ in 𝓝 0,0<w+t*z := by
    have hc : ContinuousAt (fun t : ℝ => w+t*z) 0 := by fun_prop
    exact hc (lt_mem_nhds (by simpa using hwpos))
  have he : (fun t : ℝ => f (d+t*x) (m+t*y) (w+t*z))=ᶠ[𝓝 0] fun t : ℝ => (G t).re := by
    filter_upwards [hBall,hWidth] with t ht hw'
    have h := line (t:ℂ) ht
    have h' : ComplexParameters inradius 0 (π/6) ((d+t*x:ℝ):ℂ) ((m+t*y:ℝ):ℂ) ((w+t*z:ℝ):ℂ) := by
      push_cast; exact h
    have e := congrArg Complex.re (hReal _ _ _ h' hw'.le)
    simpa only [Complex.ofReal_re,Complex.ofReal_add,Complex.ofReal_mul,G,D,N,W] using e
  obtain ⟨hs,H⟩ := second_real_restriction_bound hr hR hGD
    (fun t ht => hEstimate _ _ _ (line t (closedBall_subset_ball hR (sphere_subset_closedBall ht)))) he
  refine ⟨hs,H.trans_eq ?_⟩
  dsimp only [r,M]
  field_simp
  <;> ring

end SphericalLogEnergy.Sector
