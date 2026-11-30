/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalGradientGreen

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

theorem sphereArea_ae_ne (p x : Point) : ∀ᵐ y ∂sphereArea p, y ≠ x := by
  rw [sphereArea_eq p x,ae_iff]
  have h : chartPoint x ⁻¹' {y : Point | ¬ y ≠ x} = ∅ := by
    ext z; simp [chartPoint_ne_pole]
  rw [sphereArea,Measure.map_apply (chartPoint_lipschitz _).continuous.measurable (by simp),h,measure_empty]

private def smoothKernel (δ : ℝ) (x y : Point) := -(log (δ^2 + dist y x^2))/2

private def smoothGradient (δ : ℝ) (x y : Point) : Space :=
  (δ^2+dist y x^2)⁻¹ • ((x:Space)-⟪(y:Space),(x:Space)⟫_ℝ • (y:Space))

private theorem smoothKernel_lipschitz {δ : ℝ} (hδ : 0<δ) (x : Point) :
    ∃ L : ℝ≥0, LipschitzWith L (smoothKernel δ x) := by
  let f (r : ℝ) := -log (δ^2+r^2)/2
  have hd (r : ℝ) : HasDerivAt f (-r/(δ^2+r^2)) r := by
    have h := (((hasDerivAt_id r).pow 2).const_add (δ^2)).log (by dsimp; positivity)
    apply (h.neg.div_const 2).congr_deriv
    dsimp
    ring
  let L : ℝ≥0 := ⟨δ⁻¹,(inv_pos.mpr hδ).le⟩
  have hl : LipschitzWith L f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun r => (hd r).differentiableAt)
    intro r
    change ‖deriv f r‖ ≤ δ⁻¹
    rw [(hd r).deriv,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (show 0<δ^2+r^2 by positivity)]
    field_simp
    nlinarith [sq_nonneg (δ-|r|),sq_nonneg δ,sq_nonneg r,sq_abs r]
  exact ⟨_,hl.comp (LipschitzWith.of_dist_le_mul (K := 1) (f := fun y : Point => dist y x)
    (fun y w => by simpa [Real.dist_eq] using abs_dist_sub_le y w x))⟩

private theorem smoothGradient_eq {δ : ℝ} (hδ : 0<δ) (x y : Point) :
    smoothGradient δ x y = (dist y x^2/(δ^2+dist y x^2)) • poleGradient x y := by
  by_cases h : y=x
  · subst y
    simp [smoothGradient,poleGradient,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  · rw [smoothGradient,poleGradient,smul_smul]
    congr 1
    field_simp [dist_ne_zero.mpr h]

private theorem smoothGradient_norm_bound {δ : ℝ} (hδ : 0<δ) (x y : Point) :
    ‖smoothGradient δ x y‖ ≤ δ⁻¹ ∧ ‖smoothGradient δ x y‖ ≤ (dist y x)⁻¹ := by
  let d := dist y x
  have hd : 0 ≤ d := dist_nonneg
  have hden : 0<δ^2+d^2 := by positivity
  have hn : ‖smoothGradient δ x y‖ ≤ d/(δ^2+d^2) := by
    rw [smoothGradient_eq hδ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
    apply (mul_le_mul_of_nonneg_left (poleGradient_norm_le x y) (div_nonneg (sq_nonneg _) hden.le)).trans
    change d^2/(δ^2+d^2)*d⁻¹ ≤ _
    by_cases hz : d=0
    · simp [hz]
    · field_simp [hz]; norm_num
  constructor
  · apply hn.trans
    field_simp
    nlinarith [sq_nonneg (δ-d),sq_nonneg δ,sq_nonneg d]
  · apply hn.trans
    change d/(δ^2+d^2) ≤ d⁻¹
    by_cases hz : d=0
    · simp [hz]
    · field_simp
      nlinarith [sq_nonneg δ]

private theorem smoothKernel_hasGradient {δ : ℝ} (hδ : 0<δ) (x : Point) :
    HasMeridianGradient (smoothKernel δ x) (smoothGradient δ x) := by
  intro p
  apply ae_of_all
  intro θ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  let u := meridianUnit θ
  let q (s : ℝ) : Space := meridianPoint p u s
  let v := meridianVelocity p u r
  have H : HasDerivAt q v r := meridian_hasDerivAt p (norm_meridianUnit θ) hr
  have hnorm (s : ℝ) : ‖q s‖^2 = 1 := by rw [show ‖q s‖=1 from norm_eq_of_mem_sphere _]; norm_num
  have hortho : ⟪v,q r⟫_ℝ = 0 := by
    have h := H.norm_sq
    simp_rw [hnorm] at h
    have he := h.unique (hasDerivAt_const r 1)
    rw [real_inner_comm]
    linarith
  let c (t : ℝ) := dist (meridianPoint p u t) x
  have hden : 0<δ^2+c r^2 := by positivity
  have hd : HasDerivAt (fun t => δ^2+c t^2) (-2*⟪v,(x:Space)⟫_ℝ) r := by
    have hi := H.inner ℝ (hasDerivAt_const r (x:Space))
    have h₁ := ((hi.const_mul 2).const_sub 2).const_add (δ^2)
    have he : (fun t => δ^2+c t^2) = (fun t => δ^2+(2-2*⟪q t,(x:Space)⟫_ℝ)) := by
      funext t; dsimp [c,q]; rw [spherical_chord_sq]
    rw [he]
    exact h₁.congr_deriv (by simp)
  have hz := ((hd.log hden.ne').neg.div_const 2)
  apply hz.congr_deriv
  change _ = ⟪v,(δ^2+c r^2)⁻¹ • ((x:Space)-⟪q r,(x:Space)⟫_ℝ • q r)⟫_ℝ
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,hortho]
  ring

/-- Integrability of the genuine off-diagonal physical interaction. The
two first-order poles have distinct centers and each reciprocal chord is integrable. -/
theorem spherical_gradient_product_integrable (p : Point) {a b : Point} (hab : a ≠ b) :
    Integrable (fun y => (dist y a)⁻¹*(dist y b)⁻¹) (sphereArea p) := by
  have h := ((spherical_reciprocal_integrable p a).add (spherical_reciprocal_integrable p b)).div_const (dist a b)
  apply h.mono' (by fun_prop)
  filter_upwards [sphereArea_ae_ne p a,sphereArea_ae_ne p b] with y hy hz
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have d1 := dist_pos.mpr hy
  have d2 := dist_pos.mpr hz
  have d3 := dist_pos.mpr hab
  have ht := dist_triangle a y b
  rw [dist_comm a y] at ht
  change (dist y a)⁻¹*(dist y b)⁻¹ ≤ ((dist y a)⁻¹+(dist y b)⁻¹)/dist a b
  field_simp
  linarith

private theorem smoothKernel_bound {δ : ℝ} (hδ : 0<δ) (hδ' : δ ≤ 1) {x y : Point} (hxy : y ≠ x) :
    ‖smoothKernel δ x y‖ ≤ ‖-log (dist y x)‖+log 5 := by
  let d := dist y x
  have hd : 0 < d := dist_pos.mpr hxy
  have hd' : d ≤ 2 := by
    change dist (y:Space) (x:Space) ≤ 2
    have h := norm_sub_le (y:Space) (x:Space)
    rw [norm_eq_of_mem_sphere y,norm_eq_of_mem_sphere x] at h
    rw [dist_eq_norm]; linarith
  have h₁ : 2*log d ≤ log (δ^2+d^2) := by
    rw [← Nat.cast_ofNat (n := 2),← log_pow]
    exact log_le_log (sq_pos_of_pos hd) (by nlinarith [sq_nonneg δ])
  have h₂ : log (δ^2+d^2) ≤ log 5 := by
    apply log_le_log (by positivity)
    nlinarith [sq_le_sq' (by linarith : -1 ≤ δ) hδ',sq_le_sq' (by linarith : -2 ≤ d) hd']
  change |-(log (δ^2+d^2))/2| ≤ |-log d|+log 5
  have h₅ := log_nonneg (by norm_num : (1:ℝ)≤5)
  rw [abs_neg]
  apply abs_le.mpr
  constructor <;> linarith [neg_le_abs (log d),abs_nonneg (log d),le_abs_self (log d)]

private theorem smoothKernel_limit {x y : Point} (h : y ≠ x) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => smoothKernel (d n) x y) atTop (𝓝 (-log (dist y x))) := by
  have h' := ((hd.pow 2).add_const (dist y x^2)).log (by simpa using pow_ne_zero 2 (dist_ne_zero.mpr h))
  have he : -(2*log (dist y x))/2 = -log (dist y x) := by ring
  simpa [smoothKernel,log_pow,he] using h'.neg.div_const 2

private theorem smoothGradient_limit {x y : Point} (h : y ≠ x) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => smoothGradient (d n) x y) atTop (𝓝 (poleGradient x y)) := by
  have h' := ((hd.pow 2).add_const (dist y x^2)).inv₀ (by simpa using pow_ne_zero 2 (dist_ne_zero.mpr h))
  simpa [smoothGradient,poleGradient] using h'.smul_const ((x:Space)-⟪(y:Space),(x:Space)⟫_ℝ • (y:Space))

/-- The off-diagonal Dirichlet interaction of the actual physical site gradients.
Pairwise separation is only needed to keep the two simple poles distinct. -/
theorem spherical_cross_interaction (p : Point) {a b : Point} (hab : a ≠ b) :
    (∫ y, ⟪poleGradient a y,poleGradient b y⟫_ℝ ∂sphereArea p) =
      2*π*(-log (dist a b)-background) := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0<d n := by dsimp [d]; positivity
  have hd' (n : ℕ) : d n ≤ 1 := by dsimp [d]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have d0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hgm (n : ℕ) : Measurable (smoothGradient (d n) b) := by unfold smoothGradient; fun_prop
  have hsm (n : ℕ) : Measurable (smoothKernel (d n) b) := by
    obtain ⟨_,hf⟩ := smoothKernel_lipschitz (hd n) b
    exact hf.continuous.measurable
  have hg (n : ℕ) : (∫ y, ⟪poleGradient a y,smoothGradient (d n) b y⟫_ℝ ∂sphereArea p) =
      2*π*smoothKernel (d n) b a - (∫ y, smoothKernel (d n) b y ∂sphereArea p)/2 := by
    obtain ⟨_,hf⟩ := smoothKernel_lipschitz (hd n) b
    exact poleGradient_pairing p a hf (hgm n) ⟨_,fun y => (smoothGradient_norm_bound (hd n) b y).1⟩
      (smoothKernel_hasGradient (hd n) b)
  have hleft : Tendsto (fun n => ∫ y, ⟪poleGradient a y,smoothGradient (d n) b y⟫_ℝ ∂sphereArea p) atTop
      (𝓝 (∫ y, ⟪poleGradient a y,poleGradient b y⟫_ℝ ∂sphereArea p)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => (dist y a)⁻¹*(dist y b)⁻¹)
      (fun n => (continuous_inner.measurable.comp ((poleGradient_measurable a).prodMk (hgm n))).aestronglyMeasurable)
      (spherical_gradient_product_integrable p hab)
    · intro n
      exact .of_forall fun y => (abs_real_inner_le_norm ..).trans
        (mul_le_mul (poleGradient_norm_le ..) (smoothGradient_norm_bound (hd n) b y).2
          (norm_nonneg _) (inv_nonneg.mpr dist_nonneg))
    · filter_upwards [sphereArea_ae_ne p b] with y hy
      exact tendsto_const_nhds.inner (smoothGradient_limit hy d0)
  have hmass : Tendsto (fun n => ∫ y, smoothKernel (d n) b y ∂sphereArea p) atTop (𝓝 (4*π*background)) := by
    rw [← sphere_log_mean p b]
    apply tendsto_integral_of_dominated_convergence (fun y => ‖-log (dist y b)‖+log 5)
      (fun n => (hsm n).aestronglyMeasurable) ((sphere_log_integrable p b).norm.add (integrable_const _))
    · intro n
      filter_upwards [sphereArea_ae_ne p b] with y hy using smoothKernel_bound (hd n) (hd' n) hy
    · filter_upwards [sphereArea_ae_ne p b] with y hy using smoothKernel_limit hy d0
  have hr := ((smoothKernel_limit hab d0).const_mul (2*π)).sub (hmass.div_const 2)
  have e := tendsto_nhds_unique hleft (hr.congr fun n => (hg n).symm)
  rw [e]; ring

end SphericalLogEnergy
