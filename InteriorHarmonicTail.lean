/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EllipseGeometry
import HarmonicSeriesTail

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

def fullOrder (k : ℕ) := 6*(k+1)
def fullRadialPower (L : ℂ) (k : ℕ) := (latticeHarmonic (fullOrder k):ℂ)*L^(fullOrder k)
def fullRadialCoefficient (L A : ℂ) (u : ℝ) (k : ℕ) :=
  fullRadialPower L k*((-1:ℂ)^(k+1)+A^2*((cos ((k+1:ℕ)*π*u):ℝ)-(-1:ℂ)^(k+1)))
def fullAngularCoefficient (L A : ℂ) (u : ℝ) (k : ℕ) :=
  -A*(fullOrder k:ℂ)*fullRadialPower L k*(sin ((k+1:ℕ)*π*u):ℝ)

private theorem spacing_ratio : (0.631/spacing)^6 ≤ (0.0411:ℝ) := by
  have hs : 1.0745≤spacing := by
    unfold spacing
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have hh : sqrt 3 ≤ 1.7321 := (sqrt_le_iff.mpr (by norm_num))
    linarith
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤0.631) (by norm_num) hs
  exact (pow_le_pow_left₀ (by unfold spacing; positivity) h _).trans (by norm_num)

theorem fullPower_majorant {L : ℂ} (hL : ‖L‖≤0.631) (j : ℕ) :
    (fullOrder j:ℝ)*‖fullRadialPower L j‖ ≤ 26*(0.0411:ℝ)^(j+1) := by
  let n := fullOrder j
  have hn : 0<(n:ℝ) := by dsimp [n,fullOrder]; positivity
  have hs : 0<spacing := by unfold spacing; positivity
  have h := latticeHarmonic_bound (k:=n) (by dsimp [n,fullOrder]; omega)
  simp only [fullRadialPower,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  change (n:ℝ)*(|latticeHarmonic n| *‖L‖^n) ≤ _
  calc
    _ ≤ n*(26/(n*spacing^n)*0.631^n) := by gcongr
    _ = 26*((0.631/spacing)^6)^(j+1) := by
      rw [←pow_mul,div_pow]; dsimp [n,fullOrder]
      field_simp <;> ring
    _ ≤ _ := by gcongr; exact spacing_ratio

theorem fullMode_majorants {L A : ℂ} (hL : ‖L‖≤0.631) (hA : ‖A‖≤2.2) (u : ℝ) (j : ℕ) :
    ‖fullRadialCoefficient L A u j‖ ≤ 11*‖fullRadialPower L j‖ ∧
    ‖fullAngularCoefficient L A u j‖ ≤ 2.2*((fullOrder j:ℝ)*‖fullRadialPower L j‖) := by
  let s := (-1:ℂ)^(j+1)
  let c : ℂ := (cos ((j+1:ℕ)*π*u):ℝ)
  have hs : ‖s‖=1 := by simp [s]
  have hc : ‖c‖≤1 := by simpa only [c,Complex.norm_real,Real.norm_eq_abs] using abs_cos_le_one _
  have hq : ‖c-s‖ ≤ 2 := (norm_sub_le ..).trans (by linarith)
  have hpow := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hA
  have hd : ‖s+A^2*(c-s)‖ ≤ 11 := by
    apply (norm_add_le ..).trans
    rw [hs,norm_mul,norm_pow]
    linarith only [mul_le_mul hpow hq (norm_nonneg _) (by norm_num)]
  refine ⟨?_,?_⟩
  · unfold fullRadialCoefficient; rw [norm_mul,mul_comm (11:ℝ)]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  · unfold fullAngularCoefficient
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    calc
      _ ≤ ‖A‖*(fullOrder j:ℝ)*‖fullRadialPower L j‖*1 := by gcongr; exact abs_sin_le_one _
      _ ≤ _ := by rw [mul_one,mul_assoc]; gcongr

private theorem geo : HasSum (fun n : ℕ => (26*0.0411^13)*(0.0411:ℝ)^n)
    ((26*0.0411^13)*(1-0.0411:ℝ)⁻¹) :=
  (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem weighted_modes_tail {L : ℂ} (hL : ‖L‖≤0.631) :
    Summable (fun j : ℕ => (fullOrder (j+12):ℝ)*‖fullRadialPower L (j+12)‖) ∧
    ∑' j : ℕ, (fullOrder (j+12):ℝ)*‖fullRadialPower L (j+12)‖ ≤ 26/10^18 := by
  let f (j : ℕ) := (fullOrder (j+12):ℝ)*‖fullRadialPower L (j+12)‖
  have h (j : ℕ) : ‖f j‖ ≤ (26*0.0411^13)*(0.0411:ℝ)^j := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [f]; positivity)]
    simpa only [show j+12+1=13+j by omega,pow_add,mul_assoc] using fullPower_majorant hL (j+12)
  have hs := Summable.of_norm_bounded geo.summable h
  refine ⟨hs,?_⟩
  exact ((le_abs_self _).trans (hs.hasSum.norm_le_of_bounded geo h)).trans (by norm_num)

theorem unweighted_modes_tail {L : ℂ} (hL : ‖L‖≤0.631) :
    Summable (fun j : ℕ => ‖fullRadialPower L (j+12)‖) ∧
    ∑' j : ℕ, ‖fullRadialPower L (j+12)‖ ≤ 34/10^20 := by
  obtain ⟨hw,hbound⟩ := weighted_modes_tail hL
  let f (j : ℕ) := ‖fullRadialPower L (j+12)‖
  let g (j : ℕ) := (fullOrder (j+12):ℝ)*f j/78
  have hg : Summable g := hw.div_const 78
  have h (j : ℕ) : f j ≤ g j := by
    have ho : 78≤(fullOrder (j+12):ℝ) := by exact_mod_cast (show 78≤fullOrder (j+12) by unfold fullOrder; omega)
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right ho (norm_nonneg (fullRadialPower L (j+12))))
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hg
  refine ⟨hf,(hf.tsum_le_tsum h hg).trans ?_⟩
  dsimp only [g]
  rw [tsum_div_const]
  linarith only [hbound]

end SphericalLogEnergy.Sector
