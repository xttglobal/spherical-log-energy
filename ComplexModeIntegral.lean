/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourIntegrand
import SeriesActionError

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Finset MeasureTheory

private theorem complex_mode_pair (i j : Fin 13) (a b : ℂ) :
    (∫ x in (0:ℝ)..1, (a*(x:ℂ)^(modeOrder i-1))*(b*(x:ℂ)^(modeOrder j-1))*(x:ℂ))=
      a*b/((modeOrder i:ℂ)+modeOrder j) := by
  have h := integrate_mode_pair (modeOrder_pos i) (modeOrder_pos j) 1 1
  have H := congrArg Complex.ofReal h
  rw [←intervalIntegral.integral_ofReal] at H
  simp only [radialMode,one_mul,mul_one,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast] at H
  have e (x : ℝ) : (a*(x:ℂ)^(modeOrder i-1))*(b*(x:ℂ)^(modeOrder j-1))*(x:ℂ)=
    (a*b)*((x:ℂ)^(modeOrder i-1)*(x:ℂ)^(modeOrder j-1)*(x:ℂ)) := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,H]
  ring

theorem complex_dirichlet_integral (D E : Fin 13 → ℂ) :
    (∫ x in (0:ℝ)..1, ((∑ i,(modeOrder i:ℂ)*D i*(x:ℂ)^(modeOrder i-1))^2+
      (∑ i,E i*(x:ℂ)^(modeOrder i-1))^2)*(x:ℂ)) = complexDirichlet D E := by
  let f (i j : Fin 13) (x : ℝ) := ((modeOrder i:ℂ)*D i*(x:ℂ)^(modeOrder i-1))*
    ((modeOrder j:ℂ)*D j*(x:ℂ)^(modeOrder j-1))*(x:ℂ)
  let g (i j : Fin 13) (x : ℝ) := (E i*(x:ℂ)^(modeOrder i-1))*(E j*(x:ℂ)^(modeOrder j-1))*(x:ℂ)
  have e (x : ℝ) : ((∑ i,(modeOrder i:ℂ)*D i*(x:ℂ)^(modeOrder i-1))^2+
      (∑ i,E i*(x:ℂ)^(modeOrder i-1))^2)*(x:ℂ) = ∑ i,∑ j,(f i j x+g i j x) := by
    simp only [f,g,sq,sum_mul,mul_sum,add_mul,sum_add_distrib]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring
  have hc (i j : Fin 13) : Continuous (f i j) ∧ Continuous (g i j) := by dsimp [f,g]; constructor <;> fun_prop
  simp_rw [e]
  have hi (i : Fin 13) : Continuous (fun x => ∑ j,(f i j x+g i j x)) :=
    continuous_finsetSum _ (fun j _ => (hc i j).1.add (hc i j).2)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable ..)]
  apply sum_congr rfl
  intro i _
  have hj (j : Fin 13) : Continuous (fun x => f i j x+g i j x) := (hc i j).1.add (hc i j).2
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hj j).intervalIntegrable ..)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_add ((hc i j).1.intervalIntegrable ..) ((hc i j).2.intervalIntegrable ..),
    show (∫ x in (0:ℝ)..1,f i j x)=_ from complex_mode_pair i j _ _,
    show (∫ x in (0:ℝ)..1,g i j x)=_ from complex_mode_pair i j _ _,add_div]

theorem corrected_energy_integral {D E P Q : ℝ → ℂ}
    (hD : ContinuousOn D (Icc 0 1)) (hE : ContinuousOn E (Icc 0 1))
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1)) :
    (∫ x in (0:ℝ)..1,((D x+P x)^2+(E x+Q x)^2)*(x:ℂ)) =
      (∫ x in (0:ℝ)..1,(D x^2+E x^2)*(x:ℂ))+energyRemainder D E P Q := by
  let f (x : ℝ) := (D x^2+E x^2)*(x:ℂ)
  let g (x : ℝ) := (((D x+P x)^2-(D x)^2)+((E x+Q x)^2-(E x)^2))*(x:ℂ)
  have F : ContinuousOn f (uIcc (0:ℝ) 1) := by rw [Set.uIcc_of_le (by norm_num)]; dsimp [f]; fun_prop
  have G : ContinuousOn g (uIcc (0:ℝ) 1) := by rw [Set.uIcc_of_le (by norm_num)]; dsimp [g]; fun_prop
  change _=(∫ x in (0:ℝ)..1,f x)+(∫ x in (0:ℝ)..1,g x)
  rw [←intervalIntegral.integral_add F.intervalIntegrable G.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [f,g]
  ring

end SphericalLogEnergy.Sector
