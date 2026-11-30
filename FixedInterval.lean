/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

namespace SphericalLogEnergy.Sector

/-- Both endpoints carry the common positive denominator D. -/
structure FixedInterval where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace FixedInterval

def contains (D : ℤ) (a : FixedInterval) (x : ℝ) : Prop :=
  (a.lo:ℝ) ≤ x*D ∧ x*D ≤ a.hi

def checksAdd (a b out : FixedInterval) : Bool :=
  decide (out.lo ≤ a.lo+b.lo ∧ a.hi+b.hi ≤ out.hi)

theorem add_sound {D : ℤ} {a b out : FixedInterval} {x y : ℝ}
    (ha : contains D a x) (hb : contains D b y) (h : checksAdd a b out = true) :
    contains D out (x+y) := by
  obtain ⟨l,u⟩ := of_decide_eq_true h
  have l' : (out.lo:ℝ) ≤ a.lo+b.lo := by exact_mod_cast l
  have u' : (a.hi:ℝ)+b.hi ≤ out.hi := by exact_mod_cast u
  simpa only [contains,add_mul] using
    And.intro (l'.trans (add_le_add ha.1 hb.1)) ((add_le_add ha.2 hb.2).trans u')

def checksNeg (a out : FixedInterval) : Bool := decide (out.lo ≤ -a.hi ∧ -a.lo ≤ out.hi)

theorem neg_sound {D : ℤ} {a out : FixedInterval} {x : ℝ}
    (ha : contains D a x) (h : checksNeg a out = true) : contains D out (-x) := by
  obtain ⟨l,u⟩ := of_decide_eq_true h
  have l' : (out.lo:ℝ) ≤ -a.hi := by exact_mod_cast l
  have u' : -(a.lo:ℝ) ≤ out.hi := by exact_mod_cast u
  simpa only [contains,neg_mul] using
    And.intro (l'.trans (neg_le_neg ha.2)) ((neg_le_neg ha.1).trans u')

private theorem span_lower {x l u t b : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : b ≤ l*t) (hu : b ≤ u*t) : b ≤ x*t := by
  rcases le_total 0 t with ht | ht
  · exact hl.trans (mul_le_mul_of_nonneg_right hx.1 ht)
  · exact hu.trans (mul_le_mul_of_nonpos_right hx.2 ht)

private theorem span_upper {x l u t b : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : l*t ≤ b) (hu : u*t ≤ b) : x*t ≤ b := by
  rcases le_total 0 t with ht | ht
  · exact (mul_le_mul_of_nonneg_right hx.2 ht).trans hu
  · exact (mul_le_mul_of_nonpos_right hx.1 ht).trans hl

private theorem span_lower_right {x l u t b : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : b ≤ t*l) (hu : b ≤ t*u) : b ≤ t*x := by
  rw [mul_comm t x]
  exact span_lower hx (by simpa only [mul_comm t l] using hl) (by simpa only [mul_comm t u] using hu)

private theorem span_upper_right {x l u t b : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : t*l ≤ b) (hu : t*u ≤ b) : t*x ≤ b := by
  rw [mul_comm t x]
  exact span_upper hx (by simpa only [mul_comm t l] using hl) (by simpa only [mul_comm t u] using hu)

def checksMul (D : ℤ) (a b out : FixedInterval) : Bool :=
  let l := out.lo*D
  let u := out.hi*D
  decide (l ≤ a.lo*b.lo ∧ l ≤ a.lo*b.hi ∧ l ≤ a.hi*b.lo ∧ l ≤ a.hi*b.hi ∧
    a.lo*b.lo ≤ u ∧ a.lo*b.hi ≤ u ∧ a.hi*b.lo ≤ u ∧ a.hi*b.hi ≤ u)

theorem mul_sound {D : ℤ} (hD : 0 < D) {a b out : FixedInterval} {x y : ℝ}
    (ha : contains D a x) (hb : contains D b y) (h : checksMul D a b out = true) :
    contains D out (x*y) := by
  obtain ⟨l₁,l₂,l₃,l₄,u₁,u₂,u₃,u₄⟩ := of_decide_eq_true h
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have lo : (out.lo:ℝ)*D ≤ (x*D)*(y*D) := by
    apply span_lower ha
    · exact span_lower_right hb (by exact_mod_cast l₁) (by exact_mod_cast l₂)
    · exact span_lower_right hb (by exact_mod_cast l₃) (by exact_mod_cast l₄)
  have hi : (x*D)*(y*D) ≤ (out.hi:ℝ)*D := by
    apply span_upper ha
    · exact span_upper_right hb (by exact_mod_cast u₁) (by exact_mod_cast u₂)
    · exact span_upper_right hb (by exact_mod_cast u₃) (by exact_mod_cast u₄)
  rw [show (x*(D:ℝ))*(y*D) = (x*y*D)*D by ring] at lo hi
  exact ⟨(mul_le_mul_iff_left₀ hd).mp lo,(mul_le_mul_iff_left₀ hd).mp hi⟩

def checksInv (D : ℤ) (a out : FixedInterval) : Bool :=
  let d := D*D
  if 0 < a.lo then decide (a.lo*out.lo ≤ d ∧ a.hi*out.lo ≤ d ∧ d ≤ a.lo*out.hi ∧ d ≤ a.hi*out.hi)
  else decide (a.hi < 0 ∧ d ≤ a.lo*out.lo ∧ d ≤ a.hi*out.lo ∧ a.lo*out.hi ≤ d ∧ a.hi*out.hi ≤ d)

theorem inv_sound {D : ℤ} (hD : 0 < D) {a out : FixedInterval} {x : ℝ}
    (ha : contains D a x) (h : checksInv D a out = true) : contains D out x⁻¹ := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  unfold checksInv at h
  dsimp only at h
  split at h
  next ha₀ =>
    obtain ⟨l₁,l₂,u₁,u₂⟩ := of_decide_eq_true h
    have hx : 0 < x*(D:ℝ) := lt_of_lt_of_le (by exact_mod_cast ha₀) ha.1
    have l : x*D*(out.lo:ℝ) ≤ (D:ℝ)*D := span_upper ha (by exact_mod_cast l₁) (by exact_mod_cast l₂)
    have u : (D:ℝ)*D ≤ x*D*(out.hi:ℝ) := span_lower ha (by exact_mod_cast u₁) (by exact_mod_cast u₂)
    rw [mul_comm (x*(D:ℝ))] at l u
    have hval : x⁻¹*(D:ℝ) = D*D/(x*D) := by field_simp
    unfold contains
    rw [hval]
    exact ⟨(le_div_iff₀ hx).mpr l,(div_le_iff₀ hx).mpr u⟩
  next =>
    obtain ⟨ha₀,l₁,l₂,u₁,u₂⟩ := of_decide_eq_true h
    have hx : x*(D:ℝ) < 0 := lt_of_le_of_lt ha.2 (by exact_mod_cast ha₀)
    have l : (D:ℝ)*D ≤ x*D*(out.lo:ℝ) := span_lower ha (by exact_mod_cast l₁) (by exact_mod_cast l₂)
    have u : x*D*(out.hi:ℝ) ≤ (D:ℝ)*D := span_upper ha (by exact_mod_cast u₁) (by exact_mod_cast u₂)
    rw [mul_comm (x*(D:ℝ))] at l u
    have hval : x⁻¹*(D:ℝ) = D*D/(x*D) := by field_simp
    unfold contains
    rw [hval]
    exact ⟨(le_div_iff_of_neg hx).mpr l,(div_le_iff_of_neg hx).mpr u⟩

end FixedInterval
end SphericalLogEnergy.Sector
