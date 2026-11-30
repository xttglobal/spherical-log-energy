/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorApexRegularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Real Set
namespace SphericalLogEnergy.Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

private def angleTerm (k : ℕ) (u w : ℝ) :=
  (-1:ℝ)^(k+1)+(6*w/π)^2*(cos ((k+1:ℕ)*π*u)-(-1:ℝ)^(k+1))

private theorem angleTerm_bound (k : ℕ) (u w : ℝ) : |angleTerm k u w| ≤ harmonicAngleBound w := by
  have h := abs_sub_le (cos ((k+1:ℕ)*π*u)) 0 ((-1:ℝ)^(k+1))
  simp only [sub_zero,zero_sub,abs_neg,abs_pow,abs_neg,abs_one,one_pow] at h
  have h₂ : |cos ((k+1:ℕ)*π*u)-(-1:ℝ)^(k+1)| ≤ 2 := by linarith [abs_cos_le_one (((k+1:ℕ):ℝ)*π*u)]
  unfold angleTerm harmonicAngleBound
  apply (abs_add_le _ _).trans
  rw [abs_pow,abs_neg,abs_one,one_pow,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (6*w/π))]

private theorem angleTerm_diff (k : ℕ) (u v w : ℝ) :
    |angleTerm k u w-angleTerm k v w| ≤ (6*w/π)^2*((k+1:ℕ)*π)*|u-v| := by
  have h := abs_cos_sub_cos_le (((k+1:ℕ):ℝ)*π*u) (((k+1:ℕ):ℝ)*π*v)
  rw [← mul_sub_left_distrib,abs_mul,abs_of_nonneg (by positivity : 0≤((k+1:ℕ):ℝ)*π)] at h
  unfold angleTerm
  rw [show _+_ - (_+_) = (6*w/π)^2*(cos ((k+1:ℕ)*π*u)-cos ((k+1:ℕ)*π*v)) by ring,
    abs_mul,abs_of_nonneg (sq_nonneg _) ]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg (6*w/π))

private theorem unit_pow_diff (n : ℕ) {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |t^n-s^n| ≤ (n:ℝ)*|t-s| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show t^n*t-s^n*s = t^n*(t-s)+(t^n-s^n)*s by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht.1 _),abs_of_nonneg hs.1]
    have h₁ := mul_le_of_le_one_left (abs_nonneg (t-s)) (pow_le_one₀ (n:=n) ht.1 ht.2)
    have h₂ := mul_le_of_le_one_right (abs_nonneg (t^n-s^n)) hs.2
    push_cast
    linarith

private def radialCoeff (k : ℕ) := latticeHarmonic (6*(k+1))*clipRadius^(6*(k+1))

private def regularTerm (k : ℕ) (t u w : ℝ) := radialCoeff k*t^(6*(k+1)-1)*angleTerm k u w

/-- Dividing the polar harmonic by its normalized radius removes all coordinate
singularities needed for Lipschitz gluing at the apex. -/
def reducedHarmonic (t u w : ℝ) := ∑' k : ℕ, regularTerm k t u w

private theorem coeff_bound (k : ℕ) : |radialCoeff k| * (6*(k+1):ℕ) ≤ 26*(1/27)^(k+1) := by
  have h := weighted_harmonic_bound k clip_pos.le le_rfl
  rw [mul_assoc,abs_mul,abs_of_nonneg (by positivity : 0≤((6*(k+1):ℕ):ℝ)),mul_comm] at h
  exact h

private theorem geo_majorant : HasSum (fun k : ℕ => 26*(1/27:ℝ)^(k+1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/27) (by norm_num : (1/27:ℝ)<1)).mul_left (26*(1/27:ℝ))
  norm_num at h ⊢
  apply h.congr_fun
  intro k
  rw [pow_succ]; ring

private theorem regularTerm_summable {t : ℝ} (ht : t ∈ Icc 0 1) (u w : ℝ) :
    Summable (fun k : ℕ => regularTerm k t u w) := by
  apply Summable.of_norm_bounded (geo_majorant.summable.mul_right (harmonicAngleBound w))
  intro k
  have hn : (1:ℝ) ≤ (6*(k+1):ℕ) := by exact_mod_cast (show 1≤6*(k+1) by omega)
  have hc := (le_mul_of_one_le_right (abs_nonneg (radialCoeff k)) hn).trans (coeff_bound k)
  rw [Real.norm_eq_abs,regularTerm,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
  exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans hc)
    (angleTerm_bound k u w) (abs_nonneg _) (by positivity)

theorem reducedHarmonic_factor {r : ℝ} (hr : r ∈ Icc 0 clipRadius) (u w : ℝ) :
    harmonics r u w = (r/clipRadius)*reducedHarmonic (r/clipRadius) u w := by
  rw [reducedHarmonic,←tsum_mul_left]
  apply tsum_congr
  intro k
  let n := 6*(k+1)
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hpow : (r/clipRadius)*(r/clipRadius)^(n-1)*(clipRadius^n) = r^n := by
    rw [←pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn),div_pow,div_mul_cancel₀ _ (pow_ne_zero _ clip_pos.ne')]
  change latticeHarmonic n*r^n*angleTerm k u w = r/clipRadius*(latticeHarmonic n*clipRadius^n*(r/clipRadius)^(n-1)*angleTerm k u w)
  linear_combination -latticeHarmonic n*angleTerm k u w*hpow

private theorem regularTerm_diff (k : ℕ) {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (u v w : ℝ) :
    |regularTerm k t u w-regularTerm k s v w| ≤
      (26*(1/27:ℝ)^(k+1))*(harmonicAngleBound w*|t-s|+(6*w/π)^2*π*|u-v|) := by
  let n := 6*(k+1)
  let c := radialCoeff k
  have hn : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hn' : ((k+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show k+1≤n by dsimp [n]; omega)
  have hA : 0≤harmonicAngleBound w := by unfold harmonicAngleBound; positivity
  have h₁ : |c| * |t^(n-1)-s^(n-1)| ≤ (26*(1/27:ℝ)^(k+1))*|t-s| := calc
    _ ≤ |c| * ((n:ℝ)*|t-s|) := mul_le_mul_of_nonneg_left ((unit_pow_diff _ ht hs).trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _))) (abs_nonneg _)
    _ = (|c| * (n:ℝ))*|t-s| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coeff_bound k) (abs_nonneg _)
  have h₂ : |c| * |angleTerm k u w-angleTerm k v w| ≤ (26*(1/27:ℝ)^(k+1))*((6*w/π)^2*π*|u-v|) := calc
    _ ≤ |c| * ((6*w/π)^2*(((k+1:ℕ):ℝ)*π)*|u-v|) := mul_le_mul_of_nonneg_left (angleTerm_diff k u v w) (abs_nonneg _)
    _ = (|c| * ((k+1:ℕ):ℝ))*((6*w/π)^2*π*|u-v|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hn' (abs_nonneg c)).trans (coeff_bound k)) (by positivity)
  change |c*t^(n-1)*angleTerm k u w-c*s^(n-1)*angleTerm k v w| ≤ _
  rw [show c*t^(n-1)*angleTerm k u w-c*s^(n-1)*angleTerm k v w =
    (c*(t^(n-1)-s^(n-1)))*angleTerm k u w + (c*(angleTerm k u w-angleTerm k v w))*s^(n-1) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (pow_nonneg hs.1 _)]
  have ht₁ := mul_le_mul h₁ (angleTerm_bound k u w) (abs_nonneg _) (by positivity)
  have ht₂ := (mul_le_of_le_one_right (mul_nonneg (abs_nonneg c) (abs_nonneg (angleTerm k u w-angleTerm k v w))) (pow_le_one₀ (n:=n-1) hs.1 hs.2)).trans h₂
  linarith

theorem reducedHarmonic_lipschitz {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (u v w : ℝ) :
    |reducedHarmonic t u w - reducedHarmonic s v w| ≤ harmonicAngleBound w*|t-s|+(6*w/π)^2*π*|u-v| := by
  have h := ((regularTerm_summable ht u w).hasSum.sub (regularTerm_summable hs v w).hasSum)
  have g := geo_majorant.mul_right (harmonicAngleBound w*|t-s|+(6*w/π)^2*π*|u-v|)
  simpa [reducedHarmonic,Real.norm_eq_abs] using h.norm_le_of_bounded g (regularTerm_diff · ht hs u v w)

end SphericalLogEnergy.Sector
