/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedFacetEndpoints

noncomputable section
open Set Real Complex Filter
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

theorem effectiveSites_pairwise_separated {N : ℕ} (hN : 0 < N) {X : Configuration N}
    (hs : Separated X (2/Real.sqrt N)) (i : Fin N) {a b : ℂ}
    (ha : a ∈ effectiveSites X i (densityScale N)) (hb : b ∈ effectiveSites X i (densityScale N))
    (hne : a ≠ b) : 1/Real.sqrt π ≤ dist a b := by
  obtain ⟨z,⟨j,_,hj⟩,rfl⟩ := ha
  obtain ⟨w,⟨k,_,hk⟩,rfl⟩ := hb
  have hjk : j ≠ k := by
    rintro rfl
    exact hne (congrArg _ ((chartPoint_injective _) (hj.trans hk.symm)))
  exact effective_separation hN (-(X i)) (by simpa only [hj,hk] using hs j k hjk)

private theorem oriented_eq_norm (a : ℂ) (s t : ℝ) (hs : s^2=1) :
    ‖facetPoint a (s*t)‖^2=‖a‖^2*(1/4+t^2) := by
  rw [facetPoint,norm_mul,mul_pow,Complex.sq_norm (⟨1/2,s*t⟩:ℂ),Complex.normSq_apply]
  dsimp
  rw [show s*t*(s*t)=s^2*t^2 by ring,hs]
  ring

private theorem oriented_inner (a k : ℂ) (s t : ℝ) :
    2*⟪facetPoint a (s*t),k*a⟫_ℝ=‖a‖^2*(k.re+2*s*t*k.im) := by
  change 2*((k*a)*(starRingEnd ℂ) (facetPoint a (s*t))).re = _
  simp [facetPoint,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem oriented_crossing {S : Set ℂ} (hS : S.Finite) {a : ℂ} {R s t : ℝ}
    (hlo : facetPoint a (s*t) ∈ facetPoints S R a)
    (hmin : ∀ u, facetPoint a (s*u) ∈ facetPoints S R a → t ≤ u) :
    ‖facetPoint a (s*t)‖=R ∨ ∃ b ∈ S, b ≠ a ∧ 2*⟪facetPoint a (s*t),b⟫_ℝ=‖b‖^2 := by
  classical
  obtain ⟨hn,hb⟩ := clippedPlanarCell_mem.mp hlo.1
  by_contra! h
  have hpoint : Continuous (fun v : ℝ => facetPoint a (s*v)) := by
    have e (v : ℝ) : facetPoint a (s*v)=((1/2:ℂ)+(s*v:ℝ)*I)*a := by
      unfold facetPoint; congr 1; apply Complex.ext <;> simp
    simp_rw [e]; fun_prop
  have hlt : ∀ b ∈ S, ∀ᶠ v in 𝓝 t, 2*⟪facetPoint a (s*v),b⟫_ℝ ≤ ‖b‖^2 := by
    intro b hbs
    by_cases he : b = a
    · subst b; exact Filter.Eventually.of_forall fun v => (facetPoint_bisector a (s*v)).le
    · have strict := lt_of_le_of_ne (hb b hbs) (h.2 b hbs he)
      have hc : Continuous (fun v : ℝ => 2*⟪facetPoint a (s*v),b⟫_ℝ) := continuous_const.mul (hpoint.inner continuous_const)
      exact (hc.continuousAt.eventually_lt continuousAt_const strict).mono fun _ hv => hv.le
  have hc : Continuous (fun v : ℝ => ‖facetPoint a (s*v)‖) := hpoint.norm
  have hcirc : ∀ᶠ v in 𝓝 t, ‖facetPoint a (s*v)‖ < R :=
    hc.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_of_le_of_ne hn h.1))
  have hall : ∀ᶠ v in 𝓝 t, facetPoint a (s*v) ∈ facetPoints S R a := by
    filter_upwards [hcirc,(Filter.eventually_all_finite hS).mpr hlt] with v hv hvs
    exact ⟨clippedPlanarCell_mem.mpr ⟨hv.le,hvs⟩,facetPoint_bisector a _⟩
  obtain ⟨v,hv,hvlt⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio t))).exists
  exact hvlt.not_ge (hmin v hv)

/-- Either orientation of a positive-width clipped facet supplies the actual
lower endpoint used in the single-sector inequality. -/
theorem oriented_facet_endpoint {S : Set ℂ} (hS : S.Finite) {a : ℂ} (ha : a ≠ 0)
    (hsep : ∀ b ∈ S, 1/Real.sqrt π ≤ ‖b‖) (hpair : ∀ b ∈ S, b ≠ a → 1/Real.sqrt π ≤ dist b a)
    {s t u : ℝ} (hs : s^2=1) (htu : t<u)
    (hlo : facetPoint a (s*t) ∈ facetPoints S clipRadius a)
    (hhi : facetPoint a (s*u) ∈ facetPoints S clipRadius a)
    (hmin : ∀ v, facetPoint a (s*v) ∈ facetPoints S clipRadius a → t ≤ v) :
    FacetEndpoint (‖a‖/2) (arctan (2*t)) := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain hcircle|⟨b,hb,hba,hact⟩ := oriented_crossing hS hlo hmin
  · have hh := (clippedPlanarCell_mem.mp hhi.1).1
    have hsq := (sq_le_sq₀ (norm_nonneg _) (hcircle ▸ norm_nonneg _)).mpr hh
    rw [← hcircle,oriented_eq_norm _ _ _ hs,oriented_eq_norm _ _ _ hs,mul_le_mul_iff_right₀ (sq_pos_of_pos hn)] at hsq
    have ht : t≤0 := by by_contra! e; nlinarith [mul_pos (sub_pos.mpr htu) (show 0<u+t by linarith)]
    apply FacetEndpoint.clip
    · rw [Real.sin_arctan]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)
    · have hrad := facetPoint_norm a (s*t)
      rw [hcircle,Sector.sectorLength,Real.cos_arctan] at hrad
      rw [Real.cos_arctan]
      have hf : (2*(s*t))^2=(2*t)^2 := by nlinarith only [congrArg (fun x : ℝ => (2*t)^2*x) hs]
      rw [hf] at hrad
      exact ((eq_div_iff (one_div_ne_zero (sqrt_pos.mpr (by positivity : 0<1+(2*t)^2)).ne')).mp hrad).symm
  · let n := ‖a‖
    let k := b/a
    have hk : k*a=b := div_mul_cancel₀ _ ha
    have hn2 : 0<n^2 := sq_pos_of_pos hn
    have het : k.re+2*s*t*k.im=k.re^2+k.im^2 := by
      rw [←hk,oriented_inner,norm_mul,mul_pow,Complex.sq_norm k,Complex.normSq_apply] at hact
      exact (mul_right_inj' hn2.ne').mp (by convert hact using 1 <;> (try dsimp only [n]) <;> ring)
    have heu : k.re+2*s*u*k.im≤k.re^2+k.im^2 := by
      have h := (clippedPlanarCell_mem.mp hhi.1).2 b hb
      rw [←hk,oriented_inner,norm_mul,mul_pow,Complex.sq_norm k,Complex.normSq_apply] at h
      apply (mul_le_mul_iff_right₀ hn2).mp
      calc
        _ ≤ (k.re*k.re+k.im*k.im)*‖a‖^2 := h
        _ = _ := by dsimp only [n]; ring
    have hki : k.im ≠ 0 := by
      intro hi
      rw [hi] at het
      have h : k.re*(k.re-1)=0 := by linarith
      obtain hz|ho := mul_eq_zero.mp h
      · have hkz : k=0 := Complex.ext hz hi
        have hzb : b=0 := by simp [←hk,hkz]
        have hp := hsep b hb
        rw [hzb,norm_zero] at hp
        exact (not_le.mpr (by positivity)) hp
      · exact hba (by rw [←hk,show k=1 by exact Complex.ext (by simpa using sub_eq_zero.mp ho) (by simpa using hi),one_mul])
    have hneg : s*k.im<0 := by
      have hnon : s*k.im ≤ 0 := by
        by_contra! he
        nlinarith only [het,heu,mul_pos (sub_pos.mpr htu) he]
      exact lt_of_le_of_ne hnon (mul_ne_zero (by intro hs0; simp [hs0] at hs) hki)
    let U := n*(k.re-1/2)
    let V := -n*(s*k.im)
    have hσ : 0≤1/Real.sqrt π := by positivity
    have hnorm : ‖b‖^2=n^2*(k.re^2+k.im^2) := by rw [←hk,norm_mul,mul_pow,Complex.sq_norm k,Complex.normSq_apply]; dsimp [n]; ring
    have hdist : dist b a ^2=n^2*((k.re-1)^2+k.im^2) := by
      rw [dist_eq_norm,←hk,show k*a-a = (k-1)*a by ring,norm_mul,mul_pow,Complex.sq_norm (k-1),Complex.normSq_apply]
      simp [n]; ring
    apply FacetEndpoint.vertex U V (by dsimp [V,n]; exact mul_pos_of_neg_of_neg (by linarith) hneg)
    · have he := (sq_le_sq₀ hσ (norm_nonneg _)).mpr (hsep b hb)
      rw [hnorm] at he
      dsimp only [U,V,n] at ⊢ he
      nlinarith only [he,congrArg (fun x : ℝ => ‖a‖^2*k.im^2*x) hs]
    · have he := (sq_le_sq₀ hσ dist_nonneg).mpr (hpair b hb hba)
      rw [hdist] at he
      dsimp only [U,V,n] at ⊢ he
      nlinarith only [he,congrArg (fun x : ℝ => ‖a‖^2*k.im^2*x) hs]
    · rw [Real.tan_arctan]
      dsimp [U,V,n]
      nlinarith only [congrArg (fun x : ℝ => ‖a‖^2*x) het,congrArg (fun x : ℝ => ‖a‖^2*k.im^2*x) hs]

end SphericalLogEnergy
