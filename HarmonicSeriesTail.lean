/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeHarmonicBound

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

theorem clip_spacing_ratio : (clipRadius/spacing)^6 = 1/27 := by
  rw [show 6 = 2*3 by decide,pow_mul,div_pow,clipRadius_sq,spacing,sq_sqrt (by positivity),radiusSq]
  have h : sqrt 3 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem weighted_harmonic_bound (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ clipRadius) :
    |(6*(j+1):ℕ)*latticeHarmonic (6*(j+1))*r^(6*(j+1))| ≤ 26*(1/27)^ (j+1) := by
  let n := 6*(j+1)
  have hs : 0 < spacing := by unfold spacing; positivity
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have h := latticeHarmonic_bound (k := n) (by dsimp [n]; omega)
  change |(n:ℝ)*latticeHarmonic n*r^n| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos hn,abs_of_nonneg (pow_nonneg hr n)]
  calc
    _ ≤ ((n:ℝ)*(26/(n*spacing^n)))*clipRadius^n := by gcongr
    _ = 26*(clipRadius/spacing)^n := by rw [div_pow]; field_simp
    _ = _ := by rw [show n = 6*(j+1) by rfl,pow_mul,clip_spacing_ratio]

def harmonicTerm (r u w : ℝ) (j : ℕ) : ℝ :=
  latticeHarmonic (6*(j+1))*r^(6*(j+1))*
    ((-1:ℝ)^(j+1)+(6*w/π)^2*(cos ((j+1:ℕ)*π*u)-(-1:ℝ)^(j+1)))

private theorem angular_bound {u w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1.11) (j : ℕ) :
    |(-1:ℝ)^(j+1)+(6*w/π)^2*(cos ((j+1:ℕ)*π*u)-(-1:ℝ)^(j+1))| ≤ 11 := by
  have h₁ : |(-1:ℝ)^(j+1)| = 1 := by simp
  have h₂ : |cos ((j+1:ℕ)*π*u)-(-1:ℝ)^(j+1)| ≤ 2 := by
    exact (abs_sub_le (cos ((j+1:ℕ)*π*u)) 0 ((-1:ℝ)^(j+1))).trans (by
      simp only [sub_zero,zero_sub,abs_neg,h₁]; linarith [Real.abs_cos_le_one ((j+1:ℕ)*π*u)])
  have h₃ : (6*w/π)^2 ≤ 5 := by
    have ht : 6*w/π ≤ 2.2 := (div_le_iff₀ pi_pos).mpr (by linarith [Real.pi_gt_d2])
    have hp : 0 ≤ 6*w/π := by positivity
    nlinarith
  apply (abs_add_le _ _).trans
  rw [h₁,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num)]

private theorem harmonic_term_bound {r u w : ℝ} (hr : 0 ≤ r) (hR : r ≤ clipRadius)
    (hw : 0 ≤ w) (hw' : w ≤ 1.11) (n j : ℕ) (hj : 1 ≤ j) :
    |harmonicTerm r u w (n+(j-1))| ≤ (286/(6*j)*(1/27)^j)*(1/27)^n := by
  let k := n+(j-1)
  have hkj : k+1 = n+j := by dsimp [k]; omega
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h := weighted_harmonic_bound k hr hR
  rw [show (((6*(k+1):ℕ):ℝ)*latticeHarmonic (6*(k+1)))*r^(6*(k+1)) =
    ((6*(k+1):ℕ):ℝ)*(latticeHarmonic (6*(k+1))*r^(6*(k+1))) by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  have hm : (6*(j:ℝ))*|latticeHarmonic (6*(k+1))*r^(6*(k+1))| ≤ 26*(1/27)^(n+j) := by
    rw [← hkj]
    apply le_trans _ h
    gcongr
    exact_mod_cast (show 6*j ≤ 6*(k+1) by omega)
  have hraw := (le_div_iff₀' (by positivity : (0:ℝ) < 6*j)).mpr hm
  rw [harmonicTerm,abs_mul]
  exact (mul_le_mul hraw (angular_bound hw hw' k) (abs_nonneg _) (by positivity)).trans_eq (by
    rw [pow_add]; ring)

/-- On every physical straight sector the first twelve angular harmonics approximate the
full trial series, uniformly in its normalized angular coordinate. -/
theorem harmonics_twelve_error {d m w r : ℝ} (ha : Admissible d m w) (u : ℝ)
    (hr : 0 ≤ r) (hR : r ≤ clipRadius) :
    |harmonics r u w-∑ k ∈ range 12, harmonicTerm r u w k| ≤ 1/10^17 := by
  have hw : w ≤ 1.11 := by linarith [ha.angle_bound,ha.midpoint]
  have hterm := fun n => harmonic_term_bound (u:=u) hr hR ha.width hw n 13 (by decide)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/27)
    (by norm_num : (1/27:ℝ) < 1)).mul_left (286/(6*13)*(1/27)^13)
  have hnorm (n : ℕ) : ‖harmonicTerm r u w (n+12)‖ ≤ (286/(6*13)*(1/27)^13)*(1/27)^n :=
    hterm n
  have hs := Summable.of_norm_bounded hg.summable hnorm
  have ht := (summable_nat_add_iff (f := harmonicTerm r u w) 12).mp hs
  have hsum : HasSum (fun n => harmonicTerm r u w (n+12))
      (harmonics r u w-∑ k ∈ range 12, harmonicTerm r u w k) :=
    (hasSum_nat_add_iff' (f := harmonicTerm r u w) 12).mpr ht.hasSum
  exact (hsum.norm_le_of_bounded hg hnorm).trans (by norm_num)

/-- Uniform bound on the omitted radial harmonic powers with arbitrary angular factors
of absolute value at most one. The explicit geometric tail is also used for the pressure. -/
theorem radial_harmonic_tail {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ clipRadius)
    (phase : ℕ → ℝ) (hp : ∀ k, |phase k| ≤ 1) :
    let term := fun k : ℕ => latticeHarmonic (6*(k+1))*r^(6*(k+1))*phase k
    |(∑' k,term k) - ∑ k ∈ range 12,term k| ≤ 1/10^19 := by
  dsimp only
  let f (k : ℕ) := latticeHarmonic (6*(k+1))*r^(6*(k+1))*phase k
  have hbound (j : ℕ) : ‖f (j+12)‖ ≤ (26/78*(1/27:ℝ)^13)*(1/27)^j := by
    let n := 6*(j+12+1)
    have hn : (78:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 78 ≤ n by dsimp [n]; omega)
    have he := weighted_harmonic_bound (j+12) hr hR
    change |((n:ℝ)*latticeHarmonic n)*r^n| ≤ 26*(1/27)^(j+12+1) at he
    rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at he
    have hc := (mul_le_mul_of_nonneg_right hn (abs_nonneg (latticeHarmonic n*r^n))).trans he
    have hf : ‖f (j+12)‖ ≤ |latticeHarmonic n*r^n| := by
      change |latticeHarmonic n*r^n*phase (j+12)| ≤ _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hp _)
    apply hf.trans
    rw [show j+12+1=13+j by omega,pow_add] at hc
    linarith
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/27)
    (by norm_num : (1/27:ℝ) < 1)).mul_left (26/78*(1/27:ℝ)^13)
  have hs := (summable_nat_add_iff (f:=f) 12).mp (Summable.of_norm_bounded hg.summable hbound)
  exact (((hasSum_nat_add_iff' (f:=f) 12).mpr hs.hasSum).norm_le_of_bounded hg hbound).trans (by norm_num)

end SphericalLogEnergy.Sector
