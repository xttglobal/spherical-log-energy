/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.DerivativeTaylor

/-! The algebra behind c07's weighted Hessian enclosure and supporting-plane
bound. The numerical Hessian enclosures and covering leaves are separate checks. -/

namespace Smale7

structure Symmetric3 (α : Type*) where
  xx : α
  yy : α
  zz : α
  xy : α
  xz : α
  yz : α

def Symmetric3.eval {α : Type*} [CommRing α] (A : Symmetric3 α) (x y z : α) : α :=
  A.xx * x ^ 2 + A.yy * y ^ 2 + A.zz * z ^ 2 +
    2 * A.xy * x * y + 2 * A.xz * x * z + 2 * A.yz * y * z

/-- The scale is an exact field element; it need not be the decimal 1/10. -/
def Symmetric3.corrected {α : Type*} [Field α] (B R : Symmetric3 α) (s : α) : Symmetric3 α :=
  { xx := B.xx - R.xx - R.xy / s - R.xz / s
    yy := B.yy - R.yy - s * R.xy - R.yz
    zz := B.zz - R.zz - s * R.xz - R.yz
    xy := B.xy, xz := B.xz, yz := B.yz }

theorem weighted_cross_nonneg (h x y s : ℝ) (hs : 0 < s) :
    0 ≤ |h| * (x ^ 2 / s + s * y ^ 2) + 2 * h * x * y := by
  apply nonneg_of_mul_nonneg_right (a := s) _ hs
  by_cases hh : 0 ≤ h
  · have heq : s * (|h| * (x ^ 2 / s + s * y ^ 2) + 2 * h * x * y) =
        h * (x + s * y) ^ 2 := by
      rw [abs_of_nonneg hh]
      field_simp [ne_of_gt hs]
      <;> ring
    rw [heq]
    exact mul_nonneg hh (sq_nonneg _)
  · have hh' : h ≤ 0 := le_of_lt (lt_of_not_ge hh)
    have heq : s * (|h| * (x ^ 2 / s + s * y ^ 2) + 2 * h * x * y) =
        (-h) * (x - s * y) ^ 2 := by
      rw [abs_of_nonpos hh']
      field_simp [ne_of_gt hs]
      <;> ring
    rw [heq]
    exact mul_nonneg (neg_nonneg.mpr hh') (sq_nonneg _)

theorem Symmetric3.weightedDiagonalLower (A : Symmetric3 ℝ) (x y z s : ℝ) (hs : 0 < s) :
    (A.xx - |A.xy| / s - |A.xz| / s) * x ^ 2 +
      (A.yy - s * |A.xy| - |A.yz|) * y ^ 2 +
      (A.zz - s * |A.xz| - |A.yz|) * z ^ 2 ≤ A.eval x y z := by
  have hxy := weighted_cross_nonneg A.xy x y s hs
  have hxz := weighted_cross_nonneg A.xz x z s hs
  have hyz := weighted_cross_nonneg A.yz y z 1 (by norm_num)
  simp only [div_one, one_mul] at hyz
  dsimp [Symmetric3.eval]
  simp only [div_eq_mul_inv] at hxy hxz ⊢
  nlinarith

theorem Symmetric3.corrected_lower (H B R : Symmetric3 ℝ) (x y z s : ℝ) (hs : 0 < s)
    (hxx : B.xx - R.xx ≤ H.xx) (hyy : B.yy - R.yy ≤ H.yy) (hzz : B.zz - R.zz ≤ H.zz)
    (hxy : |H.xy - B.xy| ≤ R.xy) (hxz : |H.xz - B.xz| ≤ R.xz)
    (hyz : |H.yz - B.yz| ≤ R.yz) :
    (B.corrected R s).eval x y z ≤ H.eval x y z := by
  let C : Symmetric3 ℝ :=
    ⟨H.xx - B.xx, H.yy - B.yy, H.zz - B.zz, H.xy - B.xy, H.xz - B.xz, H.yz - B.yz⟩
  have hc := C.weightedDiagonalLower x y z s hs
  have hxy' := div_le_div_of_nonneg_right hxy (le_of_lt hs)
  have hxz' := div_le_div_of_nonneg_right hxz (le_of_lt hs)
  have hxy'' := mul_le_mul_of_nonneg_left hxy (le_of_lt hs)
  have hxz'' := mul_le_mul_of_nonneg_left hxz (le_of_lt hs)
  have hx : -R.xx - R.xy / s - R.xz / s ≤ C.xx - |C.xy| / s - |C.xz| / s := by
    dsimp [C]
    linarith
  have hy : -R.yy - s * R.xy - R.yz ≤ C.yy - s * |C.xy| - |C.yz| := by
    dsimp [C]
    linarith
  have hz : -R.zz - s * R.xz - R.yz ≤ C.zz - s * |C.xz| - |C.yz| := by
    dsimp [C]
    linarith
  have hx' := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  have hy' := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
  have hz' := mul_le_mul_of_nonneg_right hz (sq_nonneg z)
  dsimp [C, Symmetric3.eval, Symmetric3.corrected] at *
  nlinarith

/-- An exact LDL witness proves nonnegativity without trusting a numerical
positive-definiteness decision. -/
theorem Symmetric3.nonneg_of_ldl (A : Symmetric3 ℝ) (p q r u v w : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hxx : A.xx = p) (hxy : A.xy = p * u) (hxz : A.xz = p * v)
    (hyy : A.yy = q + p * u ^ 2) (hyz : A.yz = q * w + p * u * v)
    (hzz : A.zz = r + q * w ^ 2 + p * v ^ 2) (x y z : ℝ) :
    0 ≤ A.eval x y z := by
  have heq : A.eval x y z =
      p * (x + u * y + v * z) ^ 2 + q * (y + w * z) ^ 2 + r * z ^ 2 := by
    simp only [Symmetric3.eval, hxx, hxy, hxz, hyy, hyz, hzz]
    ring
  rw [heq]
  exact add_nonneg (add_nonneg (mul_nonneg hp (sq_nonneg _))
    (mul_nonneg hq (sq_nonneg _))) (mul_nonneg hr (sq_nonneg _))

theorem linear_box_lower (g x radius : ℝ) (hx : |x| ≤ radius) :
    -(radius * |g|) ≤ g * x := by
  calc
    -(radius * |g|) ≤ -(|x| * |g|) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hx (abs_nonneg g))
    _ = -|g * x| := by rw [abs_mul]; ring
    _ ≤ g * x := neg_abs_le _

/-- Any supplied point gives a supporting plane. No claim about convergence
or optimality of the routine choosing that point is needed. -/
theorem Symmetric3.supporting_plane_box (A : Symmetric3 ℝ)
    (hA : ∀ x y z, 0 ≤ A.eval x y z)
    (c gx gy gz rx ry rz u v w x y z : ℝ)
    (hx : |x| ≤ rx) (hy : |y| ≤ ry) (hz : |z| ≤ rz) :
    c - A.eval u v w / 2 -
        rx * |gx + A.xx * u + A.xy * v + A.xz * w| -
        ry * |gy + A.xy * u + A.yy * v + A.yz * w| -
        rz * |gz + A.xz * u + A.yz * v + A.zz * w| ≤
      c + gx * x + gy * y + gz * z + A.eval x y z / 2 := by
  have hq := hA (x - u) (y - v) (z - w)
  have hbx := linear_box_lower (gx + A.xx * u + A.xy * v + A.xz * w) x rx hx
  have hby := linear_box_lower (gy + A.xy * u + A.yy * v + A.yz * w) y ry hy
  have hbz := linear_box_lower (gz + A.xz * u + A.yz * v + A.zz * w) z rz hz
  dsimp [Symmetric3.eval] at *
  nlinarith

#print axioms Symmetric3.corrected_lower
#print axioms Symmetric3.nonneg_of_ldl
#print axioms Symmetric3.supporting_plane_box

end Smale7
