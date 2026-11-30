/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section

namespace SphericalLogEnergy.Sector
open Finset MeasureTheory

/-- Radial derivative and angular derivative divided by radius, in the
coordinate x = r/L. The common scale 1/L cancels with L² x dx. -/
def radialMode (p : ℕ) (c x : ℝ) : ℝ := c*x^(p-1)

theorem integrate_mode_pair {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (A B : ℝ) :
    (∫ x in (0:ℝ)..1, radialMode p A x * radialMode q B x * x) = A*B/(p+q) := by
  have e (x : ℝ) : radialMode p A x * radialMode q B x * x = (A*B)*x^(p+q-1) := by
    rw [show p+q-1 = (p-1)+(q-1)+1 by omega, pow_add, pow_add]
    simp [radialMode]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => e x), intervalIntegral.integral_const_mul,
    integral_pow]
  have hn : p+q-1+1 = p+q := by omega
  rw [← Nat.cast_add_one, hn]
  rw [zero_pow (by omega : p+q ≠ 0)]
  simp [div_eq_mul_inv, mul_assoc]

/-- Integrate the Dirichlet density of any finite family of positive
radial powers. Angular cross terms retain both orders. -/
theorem integrate_mode_sum {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 0 < p i)
    (D E : ι → ℝ) :
    (∫ x in (0:ℝ)..1,
      ((∑ i, radialMode (p i) (p i*D i) x)^2 + (∑ i, radialMode (p i) (E i) x)^2)*x) =
    ∑ i, ∑ j, ((p i*D i)*(p j*D j) + E i*E j)/(p i + p j) := by
  let f := fun (i j : ι) (x : ℝ) =>
    radialMode (p i) ((p i:ℝ)*D i) x * radialMode (p j) ((p j:ℝ)*D j) x * x +
    radialMode (p i) (E i) x * radialMode (p j) (E j) x * x
  have e (x : ℝ) : ((∑ i, radialMode (p i) (p i*D i) x)^2 +
      (∑ i, radialMode (p i) (E i) x)^2)*x = ∑ i, ∑ j, f i j x := by
    simp only [f, sq, sum_mul, mul_sum, add_mul, sum_add_distrib]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring
  rw [intervalIntegral.integral_congr (fun x _ => e x)]
  have hf (i j : ι) : Continuous (f i j) := by dsimp [f, radialMode]; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hf i j)).intervalIntegrable ..)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf i j).intervalIntegrable ..)]
  apply sum_congr rfl
  intro j _
  dsimp only [f]
  rw [intervalIntegral.integral_add
    ((by dsimp [radialMode]; fun_prop : Continuous (fun x : ℝ =>
      radialMode (p i) ((p i:ℝ)*D i) x * radialMode (p j) ((p j:ℝ)*D j) x * x)).intervalIntegrable ..)
    ((by dsimp [radialMode]; fun_prop : Continuous (fun x : ℝ =>
      radialMode (p i) (E i) x * radialMode (p j) (E j) x * x)).intervalIntegrable ..)]
  rw [integrate_mode_pair (hp i) (hp j), integrate_mode_pair (hp i) (hp j), add_div]

end SphericalLogEnergy.Sector
