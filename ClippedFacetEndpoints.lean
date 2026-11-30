/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedFacetCoordinates

noncomputable section
open Set Real Complex
open scoped InnerProductSpace
namespace SphericalLogEnergy

private theorem facetPoint_expand (a : ℂ) (t : ℝ) :
    facetPoint a t = ((1/2:ℝ) • a) + t • (I*a) := by
  rw [facetPoint,Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul]
  congr 1
  apply Complex.ext <;> simp

private theorem facetPoint_sqnorm (a : ℂ) (t : ℝ) :
    ‖facetPoint a t‖^2 = ‖a‖^2*(1/4+t^2) := by
  rw [facetPoint,norm_mul,mul_pow,Complex.sq_norm (⟨1/2,t⟩ : ℂ),Complex.normSq_apply]
  dsimp
  ring

theorem facetParameter_mem_iff {S : Set ℂ} {R : ℝ} {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    t ∈ facetParameters S R a ↔ facetPoint a t ∈ facetPoints S R a := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa [facetPoint_parameter ha hz.2] using hz
  · exact fun h => ⟨facetPoint a t,h,facetParameter_facetPoint ha t⟩

private theorem distinct_facet_slope {a b z : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hz : 2*⟪z,a⟫_ℝ = ‖a‖^2) (hz' : 2*⟪z,b⟫_ℝ = ‖b‖^2) :
    ⟪I*a,b⟫_ℝ ≠ 0 := by
  intro h
  have him : (b/a).im = 0 := by
    change (b*(starRingEnd ℂ) (I*a)).re = 0 at h
    simp [Complex.mul_re,Complex.mul_im] at h
    rw [Complex.div_im,← sub_div]
    apply div_eq_zero_iff.mpr
    left
    linarith
  let c := (b/a).re
  have he : b = c • a := by
    have h' : (c:ℂ) = b/a := Complex.ext rfl (by simp [him])
    rw [Complex.real_smul,h',div_mul_cancel₀ _ ha]
  have hc : c ≠ 0 := fun hc => hb (by simp [he,hc])
  have hn : 0 < ‖a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  rw [he,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hz'
  have eq : (c^2-c)*‖a‖^2 = 0 := by linear_combination -hz' + c*hz
  have heq := (mul_eq_zero.mp eq).resolve_right hn.ne'
  have h₁ : c = 1 := by
    have hh : c*(c-1)=0 := by linarith [show c*(c-1)=c^2-c from by ring]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
  exact hab (by simpa [h₁] using he.symm)

private theorem minmax_bounds {S : Set ℂ} {R : ℝ} {a z : ℂ} (ha : a ≠ 0) (hz : z ∈ facetPoints S R a) :
    let T := facetParameters S R a
    let lo := sInf T
    let hi := sSup T
    let t := facetParameter a z
    facetPoint a lo ∈ facetPoints S R a ∧ facetPoint a hi ∈ facetPoints S R a ∧ lo ≤ t ∧ t ≤ hi := by
  let T := facetParameters S R a
  have ht : facetParameter a z ∈ T := ⟨z,hz,rfl⟩
  have hc := facetParameters_compact S R a
  exact ⟨(facetParameter_mem_iff ha _).mp (hc.sInf_mem ⟨_,ht⟩),
    (facetParameter_mem_iff ha _).mp (hc.sSup_mem ⟨_,ht⟩),csInf_le hc.bddBelow ht,le_csSup hc.bddAbove ht⟩

private theorem angle_of_endpoint {S : Set ℂ} {R : ℝ} {a z : ℂ}
    (he : facetParameter a z = sInf (facetParameters S R a) ∨ facetParameter a z = sSup (facetParameters S R a)) :
    facetAngle a z = facetMid S R a+facetWidth S R a ∨ facetAngle a z = facetMid S R a-facetWidth S R a := by
  rcases he with he|he
  · right; unfold facetAngle facetMid facetWidth facetLower facetUpper; rw [he]; ring
  · left; unfold facetAngle facetMid facetWidth facetLower facetUpper; rw [he]; ring

theorem shared_facet_is_endpoint {S : Set ℂ} {R : ℝ} {a b z : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hbS : b ∈ S)
    (hz : z ∈ facetPoints S R a) (hz' : z ∈ facetPoints S R b) :
    facetAngle a z = facetMid S R a+facetWidth S R a ∨ facetAngle a z = facetMid S R a-facetWidth S R a := by
  set T := facetParameters S R a
  set t := facetParameter a z
  obtain ⟨hlo,hhi,htl,hth⟩ := minmax_bounds ha hz
  have hbound {v : ℝ} (hv : facetPoint a v ∈ facetPoints S R a) :
      2*(⟪(1/2:ℝ) • a,b⟫_ℝ + v*⟪I*a,b⟫_ℝ) ≤ ‖b‖^2 := by
    simpa only [facetPoint_expand,inner_add_left,real_inner_smul_left] using (clippedPlanarCell_mem.mp hv.1).2 b hbS
  have he : 2*(⟪(1/2:ℝ) • a,b⟫_ℝ + t*⟪I*a,b⟫_ℝ) = ‖b‖^2 := by
    have hx := hz'.2
    change 2*⟪z,b⟫_ℝ = ‖b‖^2 at hx
    nth_rw 1 [← facetPoint_parameter ha hz.2] at hx
    simpa only [facetPoint_expand,inner_add_left,real_inner_smul_left,t] using hx
  have hs := distinct_facet_slope ha hb hab hz.2 hz'.2
  apply angle_of_endpoint
  rcases hs.lt_or_gt with hneg|hpos
  · left
    apply le_antisymm _ htl
    by_contra! h
    nlinarith only [hbound hlo,he,mul_pos_of_neg_of_neg (sub_neg.mpr h) hneg]
  · right
    apply le_antisymm hth
    by_contra! h
    nlinarith only [hbound hhi,he,mul_pos (sub_pos.mpr h) hpos]

theorem shared_circle_is_endpoint {S : Set ℂ} {R : ℝ} {a z : ℂ} (ha : a ≠ 0)
    (hz : z ∈ facetPoints S R a) (hcircle : ‖z‖ = R) :
    facetAngle a z = facetMid S R a+facetWidth S R a ∨ facetAngle a z = facetMid S R a-facetWidth S R a := by
  obtain ⟨hlo,hhi,htl,hth⟩ := minmax_bounds ha hz
  let t := facetParameter a z
  have he : R^2 = ‖a‖^2*(1/4+t^2) := by simpa only [facetPoint_parameter ha hz.2,hcircle,t] using facetPoint_sqnorm a t
  have hp : 0 < ‖a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hb {v : ℝ} (hv : facetPoint a v ∈ facetPoints S R a) : v^2 ≤ t^2 := by
    have hc := (sq_le_sq₀ (norm_nonneg _) (hcircle ▸ norm_nonneg z)).mpr (clippedPlanarCell_mem.mp hv.1).1
    rw [facetPoint_sqnorm,he,mul_le_mul_iff_right₀ hp] at hc
    linarith
  apply angle_of_endpoint
  rcases le_total t 0 with ht|ht
  · left
    exact le_antisymm (by nlinarith [hb hlo,sq_nonneg (t-sInf (facetParameters S R a)),mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htl) ht]) htl
  · right
    apply le_antisymm hth
    exact (sq_le_sq₀ (ht.trans hth) ht).mp (hb hhi)

end SphericalLogEnergy
