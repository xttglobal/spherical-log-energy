/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedFacetClassification

noncomputable section
open Set Real
namespace SphericalLogEnergy

private theorem positive_facet_admissible {S : Set ℂ} (hS : S.Finite) {a : ℂ}
    (ha : a ∈ S) (hsep : ∀ b ∈ S, 1/sqrt π ≤ ‖b‖)
    (hpair : ∀ b ∈ S, b ≠ a → 1/sqrt π ≤ dist b a)
    {s t u m w : ℝ} (hs : s^2 = 1) (hm : 0≤m) (htu : t<u)
    (hlo : facetPoint a (s*t) ∈ facetPoints S clipRadius a)
    (hhi : facetPoint a (s*u) ∈ facetPoints S clipRadius a)
    (hmin : ∀ v, facetPoint a (s*v) ∈ facetPoints S clipRadius a → t≤v)
    (hangle₁ : m-w=arctan (2*t)) (hangle₂ : m+w=arctan (2*u)) :
    Sector.Admissible (‖a‖/2) m w := by
  have hnorm := hsep a ha
  have ha₀ : a ≠ 0 := by rintro rfl; rw [norm_zero] at hnorm; exact (not_le.mpr (by positivity)) hnorm
  have hcos := Real.cos_arctan_pos (2*u)
  have hupper := (clippedPlanarCell_mem.mp hhi.1).1
  rw [facetPoint_norm,Sector.sectorLength,Real.cos_arctan] at hupper
  have heq : (2*(s*u))^2=(2*u)^2 := by nlinarith only [congrArg (fun a : ℝ => (2*u)^2*a) hs]
  rw [heq,←Real.cos_arctan,div_le_iff₀ hcos] at hupper
  have hw := Real.arctan_strictMono (show 2*t < 2*u by linarith)
  apply admissible_of_facet (by linarith) hm (by linarith) (hangle₂ ▸ Real.arctan_lt_pi_div_two _) (hangle₂ ▸ hupper)
  rw [hangle₁]
  exact oriented_facet_endpoint hS ha₀ hsep hpair hs htu hlo hhi hmin

/-- The straight sectors of every separated configuration satisfy the domain
of the certified sector inequality, after reflection to nonnegative midpoint. -/
theorem physical_facet_admissible {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N))
    (i : Fin N) {a : ℂ} (ha : a ∈ effectiveSites X i (densityScale N))
    (hw : 0<facetWidth (effectiveSites X i (densityScale N)) clipRadius a) :
    let S := effectiveSites X i (densityScale N)
    Sector.Admissible (‖a‖/2) |facetMid S clipRadius a| (facetWidth S clipRadius a) := by
  let S := effectiveSites X i (densityScale N)
  let T := facetParameters S clipRadius a
  let l := sInf T
  let u := sSup T
  let L := arctan (2*l)
  let H := arctan (2*u)
  have hsep := effectiveSites_separated_from_origin hN hs i
  have ha₀ : a ≠ 0 := by
    rintro rfl
    have hh := hsep 0 ha
    rw [norm_zero] at hh
    exact (not_le.mpr (by positivity)) hh
  have ht : l<u := by
    change 0 < (H-L)/2 at hw
    by_contra! e
    exact (not_le.mpr (by linarith : L<H)) (Real.arctan_strictMono.monotone (by linarith : 2*u≤2*l))
  have hne : T.Nonempty := by
    by_contra! h
    change sInf T < sSup T at ht
    simp [h] at ht
  have hcomp := facetParameters_compact S clipRadius a
  have hlo := (facetParameter_mem_iff (S := S) (R := clipRadius) ha₀ l).mp (hcomp.sInf_mem hne)
  have hhi := (facetParameter_mem_iff (S := S) (R := clipRadius) ha₀ u).mp (hcomp.sSup_mem hne)
  have hp (b : ℂ) (hb : b ∈ S) (he : b ≠ a) := effectiveSites_pairwise_separated hN hs i hb ha he
  change Sector.Admissible (‖a‖/2) |(L+H)/2| ((H-L)/2)
  by_cases hm : 0≤(L+H)/2
  · rw [abs_of_nonneg hm]
    apply positive_facet_admissible (effectiveSites_finite ..) ha hsep hp (s := 1) (by norm_num) hm ht
    · simpa using hlo
    · simpa using hhi
    · intro v hv; exact csInf_le hcomp.bddBelow ((facetParameter_mem_iff ha₀ _).mpr (by simpa using hv))
    · change (L+H)/2-(H-L)/2=L; ring
    · change (L+H)/2+(H-L)/2=H; ring
  · rw [abs_of_neg (not_le.mp hm)]
    apply positive_facet_admissible (effectiveSites_finite ..) ha hsep hp (s := -1) (t := -u) (u := -l)
      (by norm_num) (by linarith) (neg_lt_neg ht)
    · simpa using hhi
    · simpa using hlo
    · intro v hv
      have hh := le_csSup hcomp.bddAbove ((facetParameter_mem_iff ha₀ _).mpr hv)
      change -1*v≤u at hh
      linarith
    · rw [mul_neg,Real.arctan_neg]; change -((L+H)/2)-(H-L)/2= -H; ring
    · rw [mul_neg,Real.arctan_neg]; change -((L+H)/2)+(H-L)/2= -L; ring

end SphericalLogEnergy
