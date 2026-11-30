/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

noncomputable section
namespace Smale7.Fast.Profile.PhysicalCells
open Set

/-- A zero of the derivative strictly between two distinct zeros, with either orientation. -/
private theorem inner_zero {f g : ℝ → ℝ} {l u a b : ℝ}
    (ha : a∈Icc l u) (hb : b∈Icc l u) (hne : a≠b) (he : f a=f b)
    (der : ∀ t∈Icc l u, HasDerivAt f (g t) t) :
    ∃ z∈Icc l u, z≠a ∧ g z=0 := by
  have ordered {p q : ℝ} (pD : p∈Icc l u) (qD : q∈Icc l u) (pq : p<q) (eq : f p=f q) :
      ∃ z∈Ioo p q, g z=0 := by
    have sub : Icc p q ⊆ Icc l u := Icc_subset_Icc pD.1 qD.2
    exact exists_hasDerivAt_eq_zero pq (fun z hz => (der z (sub hz)).continuousAt.continuousWithinAt)
      eq (fun z hz => der z (sub ⟨hz.1.le,hz.2.le⟩))
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨z,hz,hg⟩ := ordered ha hb h he
    exact ⟨z,⟨ha.1.trans hz.1.le,hz.2.le.trans hb.2⟩,hz.1.ne',hg⟩
  · obtain ⟨z,hz,hg⟩ := ordered hb ha h he.symm
    exact ⟨z,⟨hb.1.trans hz.1.le,hz.2.le.trans ha.2⟩,hz.2.ne,hg⟩

/-- A third normalized derivative evaluated inside the radial interval is the exact
cubic remainder coefficient. The argument also applies to one-sided endpoints. -/
theorem cubic_remainder {f g h k : ℝ → ℝ} {l u c s : ℝ}
    (hc : c∈Icc l u) (hs : s∈Icc l u)
    (df : ∀ t∈Icc l u, HasDerivAt f (g t) t)
    (dg : ∀ t∈Icc l u, HasDerivAt g (2*h t) t)
    (dh : ∀ t∈Icc l u, HasDerivAt h (3*k t) t) :
    ∃ z∈Icc l u, f s = f c+(s-c)*(g c+(s-c)*(h c+(s-c)*k z)) := by
  by_cases same : c=s
  · subst s; exact ⟨c,hc,by ring⟩
  let e := (f s-f c-(s-c)*g c-(s-c)^2*h c)/(s-c)^3
  let P (t : ℝ) := f t-(f c+(t-c)*g c+(t-c)^2*h c+(t-c)^3*e)
  let Q (t : ℝ) := g t-(g c+2*(t-c)*h c+3*(t-c)^2*e)
  let H (t : ℝ) := 2*h t-(2*h c+6*(t-c)*e)
  have step (t : ℝ) : HasDerivAt (fun y : ℝ => y-c) 1 t := (hasDerivAt_id t).sub_const c
  have dp (t) (ht : t∈Icc l u) : HasDerivAt P (Q t) t := by
    dsimp [P,Q]
    apply ((df t ht).sub ((((hasDerivAt_const t (f c)).add ((step t).mul_const (g c))).add
      (((step t).pow 2).mul_const (h c))).add (((step t).pow 3).mul_const e))).congr_deriv
    ring
  have dq (t) (ht : t∈Icc l u) : HasDerivAt Q (H t) t := by
    dsimp [Q,H]
    apply ((dg t ht).sub (((hasDerivAt_const t (g c)).add (((step t).const_mul 2).mul_const (h c))).add
      ((((step t).pow 2).const_mul 3).mul_const e))).congr_deriv
    ring
  have dd (t) (ht : t∈Icc l u) : HasDerivAt H (6*(k t-e)) t := by
    dsimp [H]
    apply (((dh t ht).const_mul 2).sub ((hasDerivAt_const t (2*h c)).add
      (((step t).const_mul 6).mul_const e))).congr_deriv
    ring
  have Ps : P s=0 := by dsimp [P,e]; field_simp [sub_ne_zero.mpr (Ne.symm same)] <;> ring
  obtain ⟨z,hz,nz,q⟩ := inner_zero hc hs same (by simpa [P] using Ps.symm) dp
  obtain ⟨y,hy,ny,v⟩ := inner_zero hc hz nz.symm (by simpa [Q] using q.symm) dq
  obtain ⟨w,hw,_,eq⟩ := inner_zero hc hy ny.symm (by simpa [H] using v.symm) dd
  have kw : k w=e := by linarith
  refine ⟨w,hw,?_⟩
  dsimp [P] at Ps
  rw [kw]
  linarith only [Ps]

end Smale7.Fast.Profile.PhysicalCells
