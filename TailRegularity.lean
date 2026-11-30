/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteriorModeProfiles
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set

private def tailMajorant (j : ℕ) := 286*(0.0411:ℝ)^(j+12+1)

private theorem tailMajorant_summable : Summable tailMajorant := by
  have h := (summable_nat_add_iff (f:=fun n : ℕ => (0.0411:ℝ)^n) 13).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  exact h.mul_left 286

private theorem tailTerm_bound {L A : ℂ} (hl : ‖L‖≤0.631) (ha : ‖A‖≤2.2) (u : ℝ) {x : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (j : ℕ) :
    let k := j+12
    ‖fullRadialCoefficient L A u k‖≤tailMajorant j ∧
    ‖(fullOrder k:ℂ)*fullRadialCoefficient L A u k*(x:ℂ)^(fullOrder k-1)‖≤tailMajorant j ∧
    ‖fullAngularCoefficient L A u k*(x:ℂ)^(fullOrder k-1)‖≤tailMajorant j := by
  let k := j+12
  have hn : 2≤fullOrder k := by unfold fullOrder; omega
  have hm : 1≤(fullOrder k:ℝ) := by exact_mod_cast (by omega : 1≤fullOrder k)
  have hb := fullPower_majorant hl k
  obtain ⟨hD,hE⟩ := fullMode_majorants hl ha u k
  have hP := (profile_power hx hn).trans hx.2
  have h : (fullOrder k:ℝ)*‖fullRadialCoefficient L A u k‖≤tailMajorant j := by
    apply (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans
    dsimp [tailMajorant]
    linarith only [mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤11)]
  refine ⟨(le_mul_of_one_le_left (norm_nonneg _) hm).trans h,?_,?_⟩
  · rw [norm_mul,norm_mul,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (by positivity) hP).trans h
  · rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) hP).trans
    apply hE.trans
    dsimp [tailMajorant]
    linarith only [mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2.2),
      pow_nonneg (by norm_num : (0:ℝ)≤0.0411) (k+1)]

theorem tails_continuousOn {X : Type*} [TopologicalSpace X] {B : Set X} {L A : X → ℂ} {u x : X → ℝ}
    (hL : ContinuousOn L B) (hA : ContinuousOn A B) (hu : ContinuousOn u B) (hx : ContinuousOn x B)
    (hb : ∀ t∈B, ‖L t‖≤0.631 ∧ ‖A t‖≤2.2 ∧ x t∈Icc (0:ℝ) 1) :
    ContinuousOn (fun t => tailValue (L t) (A t) (u t)) B ∧
    ContinuousOn (fun t => tailRadial (L t) (A t) (u t) (x t)) B ∧
    ContinuousOn (fun t => tailAngular (L t) (A t) (u t) (x t)) B := by
  have h (j : ℕ) (t : X) (ht : t∈B) := tailTerm_bound (hb t ht).1 (hb t ht).2.1 (u t) (hb t ht).2.2 j
  refine ⟨continuousOn_tsum ?_ tailMajorant_summable (fun j t ht => (h j t ht).1),
    continuousOn_tsum ?_ tailMajorant_summable (fun j t ht => (h j t ht).2.1),
    continuousOn_tsum ?_ tailMajorant_summable (fun j t ht => (h j t ht).2.2)⟩ <;>
    intro j <;> simp only [fullRadialCoefficient,fullAngularCoefficient,fullRadialPower] <;> fun_prop (disch := assumption)

theorem tails_differentiableOn {B : Set ℂ} (hB : IsOpen B) {L A : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L B) (hA : DifferentiableOn ℂ A B)
    (hb : ∀ t∈B, ‖L t‖≤0.631 ∧ ‖A t‖≤2.2) (u : ℝ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    DifferentiableOn ℂ (fun t => tailValue (L t) (A t) u) B ∧
    DifferentiableOn ℂ (fun t => tailRadial (L t) (A t) u x) B ∧
    DifferentiableOn ℂ (fun t => tailAngular (L t) (A t) u x) B := by
  have h (j : ℕ) (t : ℂ) (ht : t∈B) := tailTerm_bound (hb t ht).1 (hb t ht).2 u hx j
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm tailMajorant_summable ?_ hB (fun j t ht => (h j t ht).1),
    Complex.differentiableOn_tsum_of_summable_norm tailMajorant_summable ?_ hB (fun j t ht => (h j t ht).2.1),
    Complex.differentiableOn_tsum_of_summable_norm tailMajorant_summable ?_ hB (fun j t ht => (h j t ht).2.2)⟩ <;>
    intro j <;> simp only [fullRadialCoefficient,fullAngularCoefficient,fullRadialPower] <;> fun_prop (disch := assumption)

end SphericalLogEnergy.Sector
