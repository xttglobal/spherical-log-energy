/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteTraceDisk
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset

def nodeRadialC (s : ℂ) (k : Fin 12) := (latticeHarmonic (harmonicOrder k):ℂ)*s^(3*(k.val+1))
def nodePhaseC (u : ℂ) (k : Fin 12) := ((k.val+1:ℕ):ℂ)*(π:ℂ)*u
def angularSignC (k : Fin 12) : ℂ := (-1)^(k.val+1)
def modeDC (s A u : ℂ) (k : Fin 12) :=
  nodeRadialC s k*(angularSignC k+A^2*(Complex.cos (nodePhaseC u k)-angularSignC k))
def modeEC (s A u : ℂ) (k : Fin 12) :=
  -A*(harmonicOrder k:ℂ)*nodeRadialC s k*Complex.sin (nodePhaseC u k)

private def envelope (k : Fin 12) : ℚ :=
  let b := Archive.harmonicBounds[k.val]!
  let a := max |b.lo| |b.hi|
  (harmonicOrder k:ℚ)*a*(49/100:ℚ)^(3*(k.val+1))

private theorem checks : (∑ k : Fin 12,envelope k) ≤ 1/2 ∧
    (∑ k : Fin 12,envelope k*3^(k.val+1)) ≤ 1.8 := by decide +kernel

private theorem radial_majorant {s : ℂ} (hs : ‖s‖≤0.49) (k : Fin 12) :
    (harmonicOrder k:ℝ)*‖nodeRadialC s k‖ ≤ (envelope k:ℝ) := by
  obtain ⟨hl,hu⟩ := lattice_harmonics_enclosed k
  let b := Archive.harmonicBounds[k.val]!
  have hab : |latticeHarmonic (harmonicOrder k)| ≤ max |(b.lo:ℝ)| |(b.hi:ℝ)| := by
    apply abs_le.mpr
    exact ⟨by linarith [le_max_left |(b.lo:ℝ)| |(b.hi:ℝ)|,neg_abs_le (b.lo:ℝ)],
      by linarith [le_max_right |(b.lo:ℝ)| |(b.hi:ℝ)|,le_abs_self (b.hi:ℝ)]⟩
  unfold nodeRadialC envelope
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  push_cast
  calc
    _ ≤ (harmonicOrder k:ℝ)*(max |(b.lo:ℝ)| |(b.hi:ℝ)| *(0.49:ℝ)^(3*(k.val+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hab (pow_le_pow_left₀ (norm_nonneg _) hs _)
        (by positivity) ((abs_nonneg _).trans hab)) (Nat.cast_nonneg _)
    _ = _ := by norm_num [b,mul_assoc]

private theorem phases {u : ℂ} (hu : |u.im| ≤ 69/260) (k : Fin 12) :
    ‖Complex.cos (nodePhaseC u k)‖ ≤ (3:ℝ)^(k.val+1) ∧
    ‖Complex.sin (nodePhaseC u k)‖ ≤ (3:ℝ)^(k.val+1) := by
  let n := k.val+1
  have h : |(nodePhaseC u k).im| = (n:ℝ)*(π*|u.im|) := by
    have he : nodePhaseC u k=((((n:ℝ)*π:ℝ):ℂ)*u) := by dsimp [nodePhaseC,n]; push_cast; rfl
    rw [he]
    rw [Complex.im_ofReal_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos pi_pos,mul_assoc]
  have H : π*|u.im| ≤ 1 := (mul_le_mul pi_lt_d2.le hu (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hb : exp |(nodePhaseC u k).im| ≤ (3:ℝ)^n := by
    rw [h,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.mpr H).trans (by linarith [exp_one_lt_d9])) _
  exact ⟨(complex_trig_bounds _).1.trans hb,(complex_trig_bounds _).2.trans hb⟩

theorem complex_mode_bounds {s A u : ℂ} (hs : ‖s‖≤0.49) (hA : ‖A‖≤2.2) (hu : |u.im| ≤ 69/260) :
    (∑ k : Fin 12,(harmonicOrder k:ℝ)*‖modeDC s A u k‖) ≤ 12 ∧
    (∑ k : Fin 12,‖modeEC s A u k‖) ≤ 4 := by
  have ha : ‖A‖^2 ≤ 5 := ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hA).trans (by norm_num)
  have h₀ : (∑ k : Fin 12,(envelope k:ℝ)) ≤ 1/2 := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr checks.1
    push_cast at h; exact h
  have h₁ : (∑ k : Fin 12,(envelope k:ℝ)*(3:ℝ)^(k.val+1)) ≤ 1.8 := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr checks.2
    push_cast at h; convert h using 1 <;> norm_num
  have hd (k : Fin 12) : (harmonicOrder k:ℝ)*‖modeDC s A u k‖ ≤
      (envelope k:ℝ)*6+((envelope k:ℝ)*3^(k.val+1))*5 := by
    have hS : ‖angularSignC k‖ = 1 := by simp [angularSignC]
    let c := Complex.cos (nodePhaseC u k)
    have hD : ‖c-angularSignC k‖ ≤ (3:ℝ)^(k.val+1)+1 :=
      (norm_sub_le ..).trans (add_le_add (phases hu k).1 hS.le)
    have he := norm_add_le (angularSignC k) (A^2*(c-angularSignC k))
    rw [hS,norm_mul,norm_pow] at he
    have hq := he.trans (add_le_add (le_refl 1) (mul_le_mul ha hD (norm_nonneg _) (by norm_num)))
    unfold modeDC
    rw [norm_mul,←mul_assoc]
    exact (mul_le_mul (radial_majorant hs k) hq (norm_nonneg _) ((mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans (radial_majorant hs k))).trans_eq (by ring)
  have hn (k : Fin 12) : ‖modeEC s A u k‖ ≤ 2.2*((envelope k:ℝ)*3^(k.val+1)) := by
    unfold modeEC
    simp only [norm_mul,norm_neg,Complex.norm_natCast]
    rw [mul_assoc ‖A‖,mul_assoc]
    have hb := mul_le_mul (radial_majorant hs k) (phases hu k).2 (norm_nonneg _)
      ((mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans (radial_majorant hs k))
    exact mul_le_mul hA hb (by positivity) (by norm_num)
  constructor
  · apply (sum_le_sum (fun k _ => hd k)).trans
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    linarith
  · apply (sum_le_sum (fun k _ => hn k)).trans
    rw [← mul_sum]
    linarith

end SphericalLogEnergy.Sector
