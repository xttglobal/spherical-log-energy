/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Calibration
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section

namespace SphericalLogEnergy.Triangular

open Real Function InnerProductSpace

/-- Period ratio, nome, and spacing of the unit-covolume triangular lattice. -/
def tau : ℂ := ⟨1 / 2, sqrt 3 / 2⟩
def nome : ℝ := -exp (-π * sqrt 3)
def spacing : ℝ := sqrt (2 / sqrt 3)

theorem tau_eq : tau = Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_pi_div_three, sin_pi_div_three]
  apply Complex.ext <;> simp [tau]

theorem qParam_tau : Periodic.qParam 1 tau = (nome : ℂ) := by
  rw [Periodic.qParam, Complex.ofReal_one, div_one]
  have h : 2 * (π : ℂ) * Complex.I * tau =
      ((-π * sqrt 3 : ℝ) : ℂ) + (π : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [tau, Complex.mul_re, Complex.mul_im] <;> ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  simp [nome]

theorem norm_nome_lt_one : ‖nome‖ < 1 := by
  rw [nome, norm_neg, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (sqrt_pos.mpr (by norm_num))

private theorem factor_pos (n : ℕ) : 0 < 1 - nome ^ (n+1) := by
  have h := pow_lt_one₀ (norm_nonneg nome) norm_nome_lt_one (Nat.succ_ne_zero n)
  rw [← norm_pow] at h
  exact sub_pos.mpr ((le_abs_self _).trans_lt h)

/-- Absolute convergence of the real logarithmic eta product at the triangular point. -/
theorem summable_log_factors : Summable (fun n : ℕ ↦ log (1 - nome ^ (n+1))) := by
  have h : Summable (fun n : ℕ ↦ nome ^ (n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one norm_nome_lt_one)
  simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable h.neg

/-- The log norm is a convergent real series with a negative real nome. -/
theorem log_norm_eta : log ‖ModularForm.eta tau‖ =
    -π * sqrt 3 / 24 + ∑' n : ℕ, log (1 - nome ^ (n+1)) := by
  have hq : ‖(nome : ℂ)‖ < 1 := by simpa using norm_nome_lt_one
  have hf (n : ℕ) : ‖1 - (nome : ℂ) ^ (n+1)‖ = 1 - nome ^ (n+1) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (factor_pos n)]
  rw [ModularForm.eta, norm_mul, Periodic.norm_qParam]
  simp only [ModularForm.eta_q, qParam_tau, (ModularForm.multipliable_one_sub_pow hq).norm_tprod,
    hf, ← Real.rexp_tsum_eq_tprod factor_pos summable_log_factors, log_mul (exp_pos _).ne'
    (exp_pos _).ne', log_exp]
  change -2 * π * (sqrt 3 / 2) / 24 + _ = _
  ring

/-- The constant obtained from the regularized theta product in physical length units. -/
def etaConstant : ℝ := -log (2 * π / spacing) - 2 * log ‖ModularForm.eta tau‖

/-- The two translates of this convergent product occur in the Jacobi product. -/
def twist (w : ℂ) : ℂ := ∏' n : ℕ, (1 + (-(nome : ℂ) ^ (n + 1)) * w)

private theorem summable_abs_nome : Summable (fun n : ℕ ↦ ‖nome‖ ^ (n+1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) norm_nome_lt_one)

theorem differentiable_twist : Differentiable ℂ twist := by
  intro w₀
  let M := ‖w₀‖ + 1
  have h := (summable_abs_nome.mul_right M).hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n (w : ℂ) ↦ (-(nome : ℂ) ^ (n+1)) * w)
    (K := Metric.ball 0 M) Metric.isOpen_ball
    (Filter.Eventually.of_forall fun n w hw ↦ by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (show ‖w‖ < M by simpa [Metric.mem_ball] using hw).le)
    (fun n ↦ by fun_prop)
  exact (h.differentiableOn (.of_forall fun n w _ ↦ by fun_prop)
    Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, M]))

theorem twist_ne_zero {w : ℂ} (hw : ‖nome‖ * ‖w‖ < 1) : twist w ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable
  · intro n hz
    have hn : ‖nome‖ ^ (n+1) * ‖w‖ < 1 := by
      refine lt_of_le_of_lt ?_ hw
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_nome_lt_one.le)
    have he : (-(nome : ℂ) ^ (n+1)) * w = -1 := by linear_combination hz
    have H := congrArg norm he
    simp at H
    exact hn.ne (by simpa only [Real.norm_eq_abs] using H)
  · simpa only [norm_mul, norm_neg, norm_pow, Complex.norm_real] using
      summable_abs_nome.mul_right ‖w‖

open Real in
/-- Each logarithmic product factor has zero circular mean on the disk free of its zeros. -/
theorem circleAverage_log_twist {r : ℝ} (hr : ‖nome‖ * |r| < 1) :
    circleAverage (fun w : ℂ ↦ log ‖twist w‖) 0 r = 0 := by
  rw [AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_twist
      |>.mono (Set.subset_univ _))]
  · simp [twist]
  · intro u hu
    apply twist_ne_zero
    exact (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hu)
      (norm_nonneg _)).trans_lt hr

private theorem multipliable_twist (w : ℂ) :
    Multipliable (fun n : ℕ ↦ 1 + (-(nome : ℂ) ^ (n+1)) * w) := by
  apply multipliable_one_add_of_summable
  simpa only [norm_mul, norm_neg, norm_pow, Complex.norm_real] using
    summable_abs_nome.mul_right ‖w‖

open scoped ComplexConjugate in
theorem twist_conj (w : ℂ) : twist (conj w) = conj (twist w) := by
  simpa [twist] using ((multipliable_twist w).map_tprod (starRingEnd ℂ) Complex.continuous_conj).symm

private theorem twist_shift (w : ℂ) : twist w = (1-(nome:ℂ)*w) * twist ((nome:ℂ)*w) := by
  have tail (n : ℕ) : 1 + (-(nome:ℂ)^((n+1)+1))*w = 1 + (-(nome:ℂ)^(n+1))*((nome:ℂ)*w) := by
    rw [pow_succ (nome:ℂ) (n+1)]; ring
  have ht : Multipliable (fun n : ℕ ↦ 1 + (-(nome:ℂ)^((n+1)+1))*w) := by
    simp_rw [tail]; exact multipliable_twist _
  calc
    _ = (1 + (-(nome:ℂ)^(0+1)) * w) * ∏' n : ℕ, (1 + (-(nome:ℂ)^((n+1)+1)) * w) :=
      tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + (-(nome:ℂ)^(n+1))*w) ht
    _ = _ := by
      rw [tprod_congr tail]
      simp only [twist, zero_add, pow_one, neg_mul, ← sub_eq_add_neg]

private def annulusFactor (w : ℂ) := (1-w) * twist w * twist w⁻¹

private theorem annulusFactor_shift {w : ℂ} (hw : w ≠ 0) :
    annulusFactor ((nome:ℂ)*w) = -w⁻¹ * annulusFactor w := by
  have hq : (nome : ℂ) ≠ 0 := by simp [nome]
  have hi : (nome : ℂ)*((nome:ℂ)*w)⁻¹ = w⁻¹ := by field_simp
  have hj : twist ((nome:ℂ)*w)⁻¹ = (1-w⁻¹)*twist w⁻¹ := by
    simpa only [hi] using twist_shift ((nome:ℂ)*w)⁻¹
  unfold annulusFactor
  rw [← twist_shift, hj]
  field_simp
  ring

/-- The radial coordinate in the nome plane for a row of height `y`. -/
def rowRadius (y : ℝ) := exp (-2 * π * y)

/-- The unit circle carries the angular variable. Conjugating its last factor
preserves the product norm and makes the row product holomorphic on the disk. -/
def rowProduct (r : ℝ) (w : ℂ) : ℂ :=
  (1 - r*w) * twist (r*w) * twist (r⁻¹*w)

private theorem rowProduct_analytic (r : ℝ) : AnalyticOnNhd ℂ (rowProduct r) Set.univ := by
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  unfold rowProduct
  have h (k : ℝ) : Differentiable ℂ (fun w : ℂ ↦ twist (k*w)) :=
    differentiable_twist.comp (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ k*w))
  exact ((by fun_prop : Differentiable ℂ (fun w : ℂ ↦ 1-r*w)).mul (h r)).mul (h r⁻¹)

private theorem rowProduct_ne_zero {r : ℝ} (hr : ‖nome‖ < r) (hr₁ : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : rowProduct r w ≠ 0 := by
  have hr₀ : 0 < r := (norm_nonneg _).trans_lt hr
  have h₁ : ‖(r:ℂ)*w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
    exact (mul_le_of_le_one_right hr₀.le hw).trans_lt hr₁
  refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr fun h ↦ h₁.ne (by rw [← h, norm_one]))
    (twist_ne_zero ?_)) (twist_ne_zero ?_)
  · exact (mul_le_of_le_one_right (norm_nonneg _) h₁.le).trans_lt norm_nome_lt_one
  · rw [norm_mul, show ‖((r⁻¹:ℝ):ℂ)‖ = r⁻¹ by simp [abs_of_pos hr₀], ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hw).trans_lt (by rwa [← div_eq_mul_inv,
      div_lt_one hr₀])

/-- Mean height term of the zero-mean Jacobi product. -/
def rowBackground (y : ℝ) := π * (y^2 / tau.im - y + tau.im / 6)

def angularPotential (y : ℝ) (w : ℂ) :=
  rowBackground y - log ‖rowProduct (rowRadius y) w‖

private theorem radius_bounds {y : ℝ} (hy : 0 < y) (ht : y < tau.im) :
    ‖nome‖ < rowRadius y ∧ rowRadius y < 1 := by
  rw [show ‖nome‖ = exp (-2 * π * tau.im) by
    rw [nome, norm_neg, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply congrArg exp
    change -π * sqrt 3 = -2 * π * (sqrt 3 / 2)
    ring]
  unfold rowRadius
  constructor
  · rw [exp_lt_exp]; nlinarith [mul_pos pi_pos (sub_pos.mpr ht)]
  · rw [exp_lt_one_iff]; nlinarith [mul_pos pi_pos hy]

/-- Mean on a horizontal row strictly between consecutive lattice lines. -/
theorem angularPotential_rowMean {y : ℝ} (hy : 0 < y) (ht : y < tau.im) :
    circleAverage (angularPotential y) 0 1 = rowBackground y := by
  obtain ⟨hr, hr₁⟩ := radius_bounds hy ht
  have h ⦃w : ℂ⦄ (hw : w ∈ Metric.closedBall (0:ℂ) |(1:ℝ)|) :
      rowProduct (rowRadius y) w ≠ 0 :=
    rowProduct_ne_zero hr hr₁ (by simpa [Metric.mem_closedBall] using hw)
  have ha := (rowProduct_analytic (rowRadius y)).mono (Set.subset_univ (Metric.closedBall (0:ℂ) |(1:ℝ)|))
  have havg := ha.circleAverage_log_norm_of_ne_zero (fun w hw ↦ h hw)
  have hint := (ha.continuousOn.norm.log (fun w hw ↦ norm_ne_zero_iff.mpr (h hw))).mono
    Metric.sphere_subset_closedBall
  change circleAverage (fun w ↦ rowBackground y - log ‖rowProduct (rowRadius y) w‖) 0 1 = _
  rw [circleAverage_fun_sub continuousOn_const.circleIntegrable' hint.circleIntegrable',
    circleAverage_const, havg]
  simp [rowProduct, twist]

/-- The product has zero total mean after integrating its row averages over one period. -/
theorem angularPotential_mean :
    (∫ y in 0..tau.im, circleAverage (angularPotential y) 0 1) = 0 := by
  have ht : 0 < tau.im := by change 0 < sqrt 3 / 2; positivity
  calc
    _ = ∫ y in 0..tau.im, rowBackground y :=
      intervalIntegral.integral_congr_Ioo_of_le ht.le fun _ hy ↦ angularPotential_rowMean hy.1 hy.2
    _ = _ := by
      unfold rowBackground
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_div, integral_pow, integral_id, intervalIntegral.integral_const]
      · simp; field_simp; ring
      all_goals apply Continuous.intervalIntegrable; fun_prop

private def regularFactor (z : ℂ) : ℂ :=
  2 * Periodic.qParam 24 tau ^ 2 *
    twist (Complex.exp (((2 * π / spacing : ℝ) : ℂ) * Complex.I * z)) *
    twist (Complex.exp ((-((2 * π / spacing : ℝ) : ℂ) * Complex.I) * z))

private theorem regularFactor_zero : regularFactor 0 = 2 * ModularForm.eta tau ^ 2 := by
  simp [regularFactor, twist, ModularForm.eta, ModularForm.eta_q, qParam_tau, sub_eq_add_neg]
  ring

private theorem differentiableAt_regularFactor : DifferentiableAt ℂ regularFactor 0 := by
  have ht (k : ℂ) : DifferentiableAt ℂ (fun z : ℂ ↦ twist (Complex.exp (k*z))) 0 := by
    have hd := differentiable_twist (Complex.exp (k*0))
    simpa only [Function.comp_def] using hd.comp 0
      (show DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (k*z)) 0 by fun_prop)
  exact ((differentiableAt_const _).mul (ht _)).mul (ht _)

/-- Product expression for the quotient of the odd Jacobi theta function by eta,
with the spatial variable measured in the unit-covolume lattice. -/
def thetaRatio (z : ℂ) : ℂ :=
  Complex.sin (((π / spacing : ℝ) : ℂ) * z) * regularFactor z

theorem thetaRatio_hasDerivAt : HasDerivAt thetaRatio
    (((2 * π / spacing : ℝ) : ℂ) * ModularForm.eta tau ^ 2) 0 := by
  let k : ℂ := (π / spacing : ℝ)
  have hs : HasDerivAt (fun z : ℂ ↦ Complex.sin (k*z)) k 0 := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_sin (k*0)).comp 0 ((hasDerivAt_id (0:ℂ)).const_mul k)
  convert hs.mul differentiableAt_regularFactor.hasDerivAt using 1 <;>
    first | rfl | (simp [k, regularFactor_zero]; ring)

/-- Explicit theta-product potential, including its quadratic background term. -/
def thetaPotential (z : ℂ) : ℝ :=
  -log ‖thetaRatio z‖ + π * (z.im / spacing)^2 / tau.im

/-- Cancellations in the unit-covolume scaling leave the physical background `π (Im z)²`. -/
theorem area_one : spacing^2 * tau.im = 1 := by
  unfold spacing
  rw [sq_sqrt (by positivity)]
  change 2 / sqrt 3 * (sqrt 3 / 2) = 1
  field_simp [show sqrt 3 ≠ 0 by positivity]

theorem thetaRatio_differentiable : Differentiable ℂ thetaRatio := by
  have hp (k : ℂ) : Differentiable ℂ (fun z : ℂ ↦ twist (Complex.exp (k*z))) :=
    differentiable_twist.comp (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (k*z)))
  have hr : Differentiable ℂ regularFactor :=
    ((differentiable_const _).mul (hp _)).mul (hp _)
  exact (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ Complex.sin (((π / spacing : ℝ) : ℂ)*z))).mul hr

/-- Away from a zero of the Jacobi product, subtracting the Newtonian background
from the potential leaves a harmonic function. -/
theorem thetaPotential_harmonicPart {z : ℂ} (hz : thetaRatio z ≠ 0) :
    HarmonicAt (fun w : ℂ ↦ thetaPotential w - π * w.im^2) z := by
  have heq : (fun w : ℂ ↦ thetaPotential w - π * w.im^2) = (fun w ↦ -log ‖thetaRatio w‖) := by
    funext w
    unfold thetaPotential
    rw [div_pow, mul_div_assoc, div_div, area_one, div_one]
    ring
  rw [heq]
  exact ((Complex.analyticOnNhd_univ_iff_differentiable.mpr thetaRatio_differentiable
    z (Set.mem_univ _)).harmonicAt_log_norm hz).neg

def unitPhase (z : ℂ) := Complex.exp (((2 * π * z.re / spacing : ℝ) : ℂ) * Complex.I)

private theorem two_sin (t : ℂ) : 2 * Complex.sin t =
    Complex.I * Complex.exp (-t*Complex.I) * (1 - Complex.exp (2*t*Complex.I)) := by
  have he : Complex.exp (-t*Complex.I) * Complex.exp (2*t*Complex.I) =
      Complex.exp (t*Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
  calc
    _ = (Complex.exp (-t*Complex.I) - Complex.exp (t*Complex.I)) * Complex.I := by
      rw [Complex.sin]; ring
    _ = _ := by rw [← he]; ring

private def phase (z : ℂ) := ((π / spacing : ℝ) : ℂ) * z * Complex.I

private theorem thetaRatio_annulus (z : ℂ) : thetaRatio z =
    Periodic.qParam 24 tau ^ 2 * Complex.I * Complex.exp (-phase z) *
    annulusFactor (Complex.exp (2*phase z)) := by
  let t := ((π / spacing : ℝ) : ℂ) * z
  have harg : ((2*π/spacing : ℝ):ℂ)*Complex.I*z = 2*t*Complex.I := by
    dsimp [t]; push_cast; ring
  have hneg : (-((2*π/spacing : ℝ):ℂ)*Complex.I)*z = -(2*t*Complex.I) := by rw [← harg]; ring
  calc
    _ = Periodic.qParam 24 tau ^ 2 * (2*Complex.sin t) * twist (Complex.exp (2*t*Complex.I)) *
        twist (Complex.exp (-(2*t*Complex.I))) := by
      simp only [thetaRatio, regularFactor, harg, hneg, t]; ring
    _ = _ := by
      rw [two_sin, Complex.exp_neg]
      change _ = _ * Complex.exp (-(t*Complex.I)) * annulusFactor (Complex.exp (2*(t*Complex.I)))
      simp only [annulusFactor, mul_assoc, neg_mul]

/-- The quasi-period multiplier gives the second period of the regularized potential. -/
theorem thetaRatio_shift_tau (z : ℂ) : thetaRatio (z + (spacing:ℂ)*tau) =
    -Complex.exp (-((π:ℂ)*tau*Complex.I)) * (Complex.exp (2*phase z))⁻¹ * thetaRatio z := by
  let v := (π:ℂ)*tau*Complex.I
  have hs : (spacing : ℂ) ≠ 0 := by apply Complex.ofReal_ne_zero.mpr; unfold spacing; positivity
  have h : phase (z + (spacing:ℂ)*tau) = phase z + v := by
    unfold phase; dsimp [v]; push_cast; field_simp
  have hq : Complex.exp (2*v) = (nome:ℂ) := by
    rw [← qParam_tau, Periodic.qParam, Complex.ofReal_one, div_one]
    apply congrArg Complex.exp; dsimp [v]; ring
  rw [thetaRatio_annulus, h, neg_add, mul_add, Complex.exp_add, Complex.exp_add, hq,
    mul_comm _ (nome:ℂ), annulusFactor_shift (Complex.exp_ne_zero _), thetaRatio_annulus]
  ring

theorem thetaPotential_shift_tau {z : ℂ} (hz : thetaRatio z ≠ 0) :
    thetaPotential (z + (spacing:ℂ)*tau) = thetaPotential z := by
  have hs : 0 < spacing := by unfold spacing; positivity
  have ht : 0 < tau.im := by change 0 < sqrt 3 / 2; positivity
  have hy : (z + (spacing:ℂ)*tau).im / spacing = z.im / spacing + tau.im := by
    simp [Complex.mul_im]; field_simp
  have h₁ : (-((π:ℂ)*tau*Complex.I)).re = π*tau.im := by simp [Complex.mul_im]
  have h₂ : (2*phase z).re = -2*π*(z.im / spacing) := by
    simp [phase, Complex.mul_im]; ring
  unfold thetaPotential
  rw [thetaRatio_shift_tau, norm_mul, norm_mul, norm_neg, norm_inv,
    Complex.norm_exp, Complex.norm_exp, h₁, h₂, log_mul (by positivity) (norm_ne_zero_iff.mpr hz),
    log_mul (exp_pos _).ne' (by positivity), log_inv, log_exp, log_exp, hy]
  field_simp
  ring

theorem thetaPotential_periodic : Periodic thetaPotential (spacing:ℂ) := by
  intro z
  have hs : (spacing : ℂ) ≠ 0 := by apply Complex.ofReal_ne_zero.mpr; unfold spacing; positivity
  have h : phase (z + spacing) = phase z + π * Complex.I := by
    unfold phase; push_cast; field_simp
  have hn : ‖thetaRatio (z+spacing)‖ = ‖thetaRatio z‖ := by
    rw [thetaRatio_annulus, h, neg_add, mul_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_neg_pi_mul_I, ← mul_assoc (2:ℂ) (π:ℂ), Complex.exp_two_pi_mul_I, thetaRatio_annulus]
    simp
  simp [thetaPotential, hn]

open scoped ComplexConjugate in
/-- The angular product and the theta potential agree pointwise between adjacent lattice rows. -/
theorem thetaPotential_eq_angular {z : ℂ} (hy : 0 < z.im / spacing) (ht : z.im / spacing < tau.im) :
    thetaPotential z = angularPotential (z.im / spacing) (unitPhase z) := by
  let y := z.im / spacing
  let r := rowRadius y
  let u := unitPhase z
  let t := ((π / spacing : ℝ) : ℂ) * z
  let Q := Periodic.qParam 24 tau
  have hu : ‖u‖ = 1 := by simp [u, unitPhase, Complex.norm_exp]
  have hconj : conj u = u⁻¹ := by
    simp only [u, unitPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_neg, mul_neg]
  have he : Complex.exp (2*t*Complex.I) = (r:ℂ)*u := by
    rw [show (r:ℂ)*u = Complex.exp (((-2*π*y : ℝ) : ℂ) +
      ((2*π*z.re/spacing : ℝ) : ℂ)*Complex.I) by rw [Complex.exp_add, ← Complex.ofReal_exp]; rfl]
    apply congrArg Complex.exp
    apply Complex.ext <;> simp [t, y, Complex.mul_re, Complex.mul_im] <;> ring
  have hem : Complex.exp (-(2*t*Complex.I)) = conj (((r⁻¹ : ℝ):ℂ)*u) := by
    rw [Complex.exp_neg, he]
    simp [hconj, mul_comm]
  have hp : thetaRatio z = Q^2 * (Complex.I * Complex.exp (-t*Complex.I)) *
      ((1-(r:ℂ)*u) * twist ((r:ℂ)*u) * conj (twist (((r⁻¹ : ℝ):ℂ)*u))) := by
    have harg : ((2*π/spacing : ℝ):ℂ)*Complex.I*z = 2*t*Complex.I := by
      dsimp [t]; push_cast; ring
    have hneg : (-((2*π/spacing : ℝ):ℂ)*Complex.I)*z = -(2*t*Complex.I) := by
      rw [← harg]; ring
    calc
      _ = Q^2 * (2 * Complex.sin t) * twist (Complex.exp (2*t*Complex.I)) *
          twist (Complex.exp (-(2*t*Complex.I))) := by
        simp only [thetaRatio, regularFactor, harg, hneg, Q, t]; ring
      _ = _ := by rw [two_sin, he, hem, twist_conj]; ring
  have hnorm : ‖thetaRatio z‖ = Real.exp (-2*π*tau.im/24) ^ 2 *
      Real.exp (π*y) * ‖rowProduct r u‖ := by
    have hr : t.im = π*y := by simp [t, y, Complex.mul_im]; ring
    simp [hp, Q, rowProduct, Periodic.norm_qParam, Complex.norm_exp, hr]
  obtain ⟨hr₀, hr₁⟩ := radius_bounds hy ht
  have hn : rowProduct r u ≠ 0 := rowProduct_ne_zero hr₀ hr₁ hu.le
  change -log ‖thetaRatio z‖ + π*y^2/tau.im = rowBackground y - log ‖rowProduct r u‖
  rw [hnorm, log_mul (by positivity) (norm_ne_zero_iff.mpr hn),
    log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp, log_exp, rowBackground]
  ring

/-- A rectangular period cell, with angular horizontal coordinate and scaled vertical height. -/
def cellPoint (angle y : ℝ) : ℂ := ⟨spacing * angle / (2*π), spacing*y⟩

/-- Integrating the physical theta potential over one rectangular period cell gives zero.
The singular boundary rows are null for the outer height integral. -/
theorem thetaPotential_mean :
    (∫ y in 0..tau.im, (2 * π)⁻¹ * ∫ angle in 0..2*π, thetaPotential (cellPoint angle y)) = 0 := by
  refine Eq.trans ?_ angularPotential_mean
  have hs : spacing ≠ 0 := by unfold spacing; positivity
  have ht : 0 < tau.im := by change 0 < sqrt 3 / 2; positivity
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro y hy
  dsimp only
  rw [Real.circleAverage_def, smul_eq_mul]
  apply congrArg ((2*π)⁻¹ * ·)
  apply intervalIntegral.integral_congr
  intro angle _
  change thetaPotential (cellPoint angle y) = angularPotential y (circleMap 0 1 angle)
  have hheight : (cellPoint angle y).im / spacing = y := by
    change spacing * y / spacing = y; field_simp
  have hphase : unitPhase (cellPoint angle y) = circleMap 0 1 angle := by
    simp only [unitPhase, circleMap_zero, Complex.ofReal_one, one_mul]
    have h : 2 * π * (cellPoint angle y).re / spacing = angle := by
      change 2 * π * (spacing*angle/(2*π)) / spacing = angle
      field_simp
    rw [h]
  rw [thetaPotential_eq_angular (z := cellPoint angle y) (by simpa only [hheight] using hy.1)
    (by simpa only [hheight] using hy.2), hheight, hphase]

/-- Removing the logarithmic pole of the explicit potential gives the eta constant. -/
theorem thetaPotential_regularPart :
    Filter.Tendsto (fun z : ℂ ↦ thetaPotential z + log ‖z‖)
      (nhdsWithin 0 {0}ᶜ) (nhds etaConstant) := by
  let d : ℂ := ((2 * π / spacing : ℝ) : ℂ) * ModularForm.eta tau ^ 2
  have hs : 0 < spacing := by unfold spacing; positivity
  have he : ModularForm.eta tau ≠ 0 :=
    ModularForm.eta_ne_zero (show 0 < sqrt 3 / 2 by positivity)
  have hd : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ he)
  have h0 : thetaRatio 0 = 0 := by simp [thetaRatio]
  have hl : Filter.Tendsto (fun z ↦ thetaRatio z / z) (nhdsWithin 0 {0}ᶜ) (nhds d) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, h0, d] using thetaRatio_hasDerivAt.tendsto_slope_zero
  have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hd)).tendsto.comp hl.norm
  have hquad : Continuous (fun z : ℂ ↦ π * (z.im / spacing)^2 / tau.im) := by fun_prop
  have hlim := hlog.neg.add (hquad.continuousAt (x := (0:ℂ))).continuousWithinAt.tendsto
  have hc : -log ‖d‖ = etaConstant := by
    have hk : 0 < 2 * π / spacing := by positivity
    rw [etaConstant, show ‖d‖ = (2 * π / spacing) * ‖ModularForm.eta tau‖^2 by
      simp [d, abs_of_pos pi_pos, abs_of_pos hs],
      log_mul hk.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr he)), log_pow]
    ring
  apply Filter.Tendsto.congr' _ (by simpa [hc] using hlim)
  filter_upwards [hl.eventually_ne hd, self_mem_nhdsWithin] with z h hz
  have hθ : thetaRatio z ≠ 0 := by intro hzero; simp [hzero] at h
  change z ≠ 0 at hz
  rw [log_div (norm_ne_zero_iff.mpr hθ) (norm_ne_zero_iff.mpr hz), thetaPotential]
  ring

/-- The single special-value input needed to express the eta norm using Gamma. -/
def hexagonalEtaValue : Prop :=
  ‖ModularForm.eta tau‖ = (3 : ℝ) ^ (1 / 8 : ℝ) * Gamma (1 / 3) ^ (3 / 2 : ℝ) / (2 * π)

/-- Euler reflection removes the complementary gamma factor in the class-number-one
Chowla–Selberg product for discriminant `−3`. -/
theorem hexagonalEtaValue_of_chowlaSelberg
    (h : ‖ModularForm.eta tau‖ = (2*π*3) ^ (-(1/4) : ℝ) *
      (Gamma (1/3) / Gamma (2/3)) ^ (3/4 : ℝ)) : hexagonalEtaValue := by
  have hg₁ : 0 < Gamma (1/3) := Gamma_pos_of_pos (by norm_num)
  have hg₂ : 0 < Gamma (2/3) := Gamma_pos_of_pos (by norm_num)
  have href : log (Gamma (1/3)) + log (Gamma (2/3)) = log (2*π) - log 3 / 2 := by
    have hr := Gamma_mul_Gamma_one_sub (1/3)
    rw [show 1 - 1/3 = (2/3 : ℝ) by norm_num, show π*(1/3) = π/3 by ring, sin_pi_div_three] at hr
    rw [← log_mul hg₁.ne' hg₂.ne', hr, show π / (sqrt 3 / 2) = 2*π / sqrt 3 by ring,
      log_div (by positivity) (by positivity), log_sqrt (by norm_num)]
  unfold hexagonalEtaValue
  rw [h]
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (rpow_pos_of_pos (by positivity : 0 < 2*π*3) _).ne'
      (rpow_pos_of_pos (div_pos hg₁ hg₂) _).ne', log_rpow (by positivity : 0 < 2*π*3),
    log_rpow (div_pos hg₁ hg₂), log_mul (by positivity : 2*π ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
    log_div hg₁.ne' hg₂.ne', log_div (by positivity) (by positivity),
    log_mul (rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) _).ne' (rpow_pos_of_pos hg₁ _).ne',
    log_rpow (by norm_num : (0:ℝ) < 3), log_rpow hg₁]
  linarith

theorem etaConstant_eq_of_hexagonalEtaValue (h : hexagonalEtaValue) :
    etaConstant = latticeConstant := by
  have hg : 0 < Gamma (1 / 3) := Gamma_pos_of_pos (by norm_num)
  have ht : (0 : ℝ) < 3 := by norm_num
  unfold etaConstant latticeConstant
  rw [show ‖ModularForm.eta tau‖ = _ from h]
  rw [log_div (by positivity) (show spacing ≠ 0 by unfold spacing; positivity),
    log_div (by positivity) (by positivity),
    log_mul (rpow_pos_of_pos ht _).ne' (rpow_pos_of_pos hg _).ne',
    log_rpow ht, log_rpow hg, spacing, log_sqrt (by positivity),
    log_div (by norm_num) (by positivity), log_sqrt (by norm_num)]
  ring

theorem bhs_of_hexagonalEtaValue (h : hexagonalEtaValue) :
    etaConstant + log (4 * π) / 2 = bhs := by
  rw [etaConstant_eq_of_hexagonalEtaValue h, coefficient_shift]

private theorem annulusFactor_zero_iff {w : ℂ} (hw : w ≠ 0) :
    annulusFactor w = 0 ↔ ∃ m : ℤ, w = (nome:ℂ)^m := by
  have hq : (nome:ℂ) ≠ 0 := by simp [nome]
  constructor
  · contrapose!
    intro h
    have hn (u : ℂ) (hu : ∀ n : ℕ, (nome:ℂ)^(n+1)*u ≠ 1) : twist u ≠ 0 := by
      apply tprod_one_add_ne_zero_of_summable
      · intro n e; apply hu n; linear_combination -e
      · simpa only [norm_mul, norm_neg, norm_pow, Complex.norm_real] using summable_abs_nome.mul_right ‖u‖
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_) (hn w ?_)) (hn w⁻¹ ?_)
    · simpa [ne_comm] using h 0
    · intro n e
      apply h (-((n+1:ℕ):ℤ))
      rw [zpow_neg, zpow_natCast, ← one_div]
      exact (eq_div_iff (pow_ne_zero _ hq)).mpr (by simpa only [mul_comm] using e)
    · intro n e
      apply h ((n+1:ℕ):ℤ)
      rw [zpow_natCast]
      rw [← div_eq_mul_inv, div_eq_iff hw, one_mul] at e
      exact e.symm
  · rintro ⟨m, rfl⟩
    clear hw
    have step (k : ℤ) : annulusFactor ((nome:ℂ)^(k+1)) = 0 ↔ annulusFactor ((nome:ℂ)^k) = 0 := by
      rw [zpow_add_one₀ hq, mul_comm _ (nome:ℂ), annulusFactor_shift (zpow_ne_zero _ hq)]
      simp [zpow_ne_zero k hq]
    refine Int.induction_on m (by simp [annulusFactor]) (fun n ih ↦ (step n).mpr ih) ?_
    intro n ih
    apply (step (-n-1)).mp
    simpa using ih

/-- The actual lattice in physical coordinates. -/
def lattice : Set ℂ := {z | ∃ k m : ℤ, z = (spacing:ℂ)*((k:ℂ)+(m:ℂ)*tau)}

/-- The zeros of the entire theta product are precisely the sites of the triangular lattice. -/
theorem thetaRatio_zero_iff (z : ℂ) : thetaRatio z = 0 ↔ z ∈ lattice := by
  have hs : (spacing:ℂ) ≠ 0 := by apply Complex.ofReal_ne_zero.mpr; unfold spacing; positivity
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hq : Complex.exp (2*π*Complex.I*tau) = nome := by
    simpa only [Periodic.qParam, Complex.ofReal_one, div_one] using qParam_tau
  have hphase : 2*phase z = (2*(π:ℂ)*Complex.I)*z / spacing := by
    unfold phase; push_cast; ring
  have hf : Periodic.qParam 24 tau ^ 2 * Complex.I * Complex.exp (-phase z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Periodic.qParam_ne_zero _)) Complex.I_ne_zero) (Complex.exp_ne_zero _)
  rw [thetaRatio_annulus, mul_eq_zero, or_iff_right hf, annulusFactor_zero_iff (Complex.exp_ne_zero _)]
  constructor
  · rintro ⟨m, hm⟩
    rw [← hq, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int, hphase] at hm
    obtain ⟨k, hk⟩ := hm
    refine ⟨k, m, mul_left_cancel₀ (a := 2*(π:ℂ)*Complex.I) (by simp [hπ]) ?_⟩
    calc
      _ = ((2*(π:ℂ)*Complex.I)*z / spacing) * spacing := by field_simp
      _ = _ := by rw [hk]; ring
  · rintro ⟨k, m, hk⟩
    refine ⟨m, ?_⟩
    rw [← hq, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int, hphase]
    refine ⟨k, ?_⟩
    rw [hk]; field_simp; ring

/-- The smooth harmonic remainder of the lattice potential on the punctured plane. -/
theorem harmonic_off_lattice {z : ℂ} (hz : z ∉ lattice) :
    HarmonicAt (fun w : ℂ ↦ thetaPotential w - π * w.im^2) z :=
  thetaPotential_harmonicPart ((thetaRatio_zero_iff z).not.mpr hz)

open scoped Laplacian in
/-- The background density is one in the ordinary planar Laplace equation. -/
theorem laplacian_off_lattice {z : ℂ} (hz : z ∉ lattice) : (Δ thetaPotential) z = 2*π := by
  let q (w : ℂ) := π * w.im^2
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (Complex.imCLM.contDiff.pow 2)
  have H := harmonic_off_lattice hz
  have he : thetaPotential = (fun w : ℂ ↦ thetaPotential w - π*w.im^2) + q := by
    funext w; simp [q]
  rw [he, H.1.laplacian_add hq.contDiffAt, H.2.self_of_nhds, Pi.zero_apply, zero_add]
  have hd : Differentiable ℝ (fderiv ℝ q) :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have firstDerivative (v : ℂ) : (fun w ↦ fderiv ℝ q w v) = fun w : ℂ ↦ (2*π*v.im)*w.im := by
    funext w
    have hh := ((Complex.imCLM.hasFDerivAt (x:=w)).mul (Complex.imCLM.hasFDerivAt (x:=w))).const_mul π
    have he' : q = fun x : ℂ ↦ π * (Complex.imCLM x * Complex.imCLM x) := by
      funext x; simp [q, pow_two]
    change HasFDerivAt (fun x : ℂ ↦ π * (Complex.imCLM x * Complex.imCLM x)) _ w at hh
    rw [he']
    rw [hh.fderiv]; simp; ring
  have second (v : ℂ) : fderiv ℝ (fderiv ℝ q) z v v = (2*π*v.im)*v.im := by
    have e : fderiv ℝ (fun w ↦ fderiv ℝ q w v) z v = fderiv ℝ (fderiv ℝ q) z v v := by
      rw [fderiv_clm_apply (u := fun _ ↦ v) (hd z) (differentiableAt_const _)]; simp
    rw [← e, firstDerivative]
    have h₁ := (Complex.imCLM.hasFDerivAt (x:=z)).const_mul (2*π*v.im)
    change HasFDerivAt (fun w : ℂ ↦ (2*π*v.im)*w.im) _ z at h₁
    rw [h₁.fderiv]; simp
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, second]

end SphericalLogEnergy.Triangular
