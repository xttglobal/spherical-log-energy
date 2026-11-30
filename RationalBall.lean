/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

noncomputable section
namespace SphericalLogEnergy.Sector

structure RationalBall where
  center : ℚ
  error : ℚ

def RationalBall.mem (b : RationalBall) (x : ℝ) := |x-(b.center:ℝ)| ≤ (b.error:ℝ)
def RationalBall.point (c : ℚ) : RationalBall := ⟨c,0⟩
def RationalBall.add (a b : RationalBall) : RationalBall := ⟨a.center+b.center,a.error+b.error⟩
def RationalBall.neg (a : RationalBall) : RationalBall := ⟨-a.center,a.error⟩
def RationalBall.mul (a b : RationalBall) : RationalBall :=
  ⟨a.center*b.center,a.error*(|b.center|+b.error)+|a.center| * b.error⟩
def RationalBall.pow (a : RationalBall) : ℕ → RationalBall
  | 0 => .point 1
  | n+1 => (a.pow n).mul a

theorem RationalBall.point_mem (c : ℚ) : (RationalBall.point c).mem (c:ℝ) := by simp [mem,point]

theorem RationalBall.add_mem {a b : RationalBall} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x+y) := by
  dsimp [mem,add] at *
  push_cast
  rw [show x+y-((a.center:ℝ)+b.center) = (x-a.center)+(y-b.center) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem RationalBall.neg_mem {a : RationalBall} {x : ℝ} (hx : a.mem x) : a.neg.mem (-x) := by
  dsimp [mem,neg] at *
  push_cast
  rw [show -x-(-(a.center:ℝ)) = -(x-a.center) by ring,abs_neg]
  exact hx

theorem RationalBall.mul_mem {a b : RationalBall} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x*y) := by
  dsimp [mem,mul] at *
  push_cast
  have hnorm : |y| ≤ |(b.center:ℝ)|+b.error := by
    calc |y| = |(b.center:ℝ)+(y-b.center)| := by congr 1; ring
         _ ≤ _ := (abs_add_le _ _).trans (add_le_add (le_refl _) hy)
  rw [show x*y-(a.center:ℝ)*b.center = (x-a.center)*y+a.center*(y-b.center) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hnorm (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

theorem RationalBall.pow_mem {a : RationalBall} {x : ℝ} (hx : a.mem x) (n : ℕ) :
    (a.pow n).mem (x^n) := by
  induction n with
  | zero => simpa [pow] using point_mem 1
  | succ n ih => simpa [pow,pow_succ] using mul_mem ih hx

end SphericalLogEnergy.Sector
