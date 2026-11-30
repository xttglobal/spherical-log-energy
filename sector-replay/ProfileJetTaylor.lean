/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialRange
import RadialApply

namespace Smale7.Fast.Profile.ProfileJets
open LeanCert.Core PhysicalCells Set Filter
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

private theorem first_remainder {f g : ℝ → ℝ} {l u c s : ℝ}
    (hc : c ∈ Icc l u) (hs : s ∈ Icc l u) (hne : c ≠ s)
    (df : ∀ t ∈ Icc l u, HasDerivAt f (g t) t) :
    ∃ z ∈ Icc l u, z ≠ c ∧ f s = f c+(s-c)*g z := by
  have ordered {p q : ℝ} (hp : p ∈ Icc l u) (hq : q ∈ Icc l u) (pq : p < q) :
      ∃ z ∈ Ioo p q, f q = f p+(q-p)*g z := by
    have sub : Icc p q ⊆ Icc l u := Icc_subset_Icc hp.1 hq.2
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f g pq
      (fun t ht => (df t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => df t (sub ⟨ht.1.le,ht.2.le⟩))
    have he := (eq_div_iff (sub_ne_zero.mpr pq.ne')).mp e
    exact ⟨z,hz,by linarith only [he]⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z,hz,e⟩ := ordered hc hs h
    exact ⟨z,⟨hc.1.trans hz.1.le,hz.2.le.trans hs.2⟩,hz.1.ne',e⟩
  · obtain ⟨z,hz,e⟩ := ordered hs hc h
    exact ⟨z,⟨hs.1.trans hz.1.le,hz.2.le.trans hc.2⟩,hz.2.ne,by linarith only [e]⟩

/-- The same third-derivative enclosure controls the quadratic remainder of f′. -/
private theorem derivative_remainder {g h k : ℝ → ℝ} {l u c s : ℝ}
    (hc : c ∈ Icc l u) (hs : s ∈ Icc l u)
    (dg : ∀ t ∈ Icc l u, HasDerivAt g (2*h t) t)
    (dh : ∀ t ∈ Icc l u, HasDerivAt h (3*k t) t) :
    ∃ z ∈ Icc l u, g s = g c+(s-c)*(2*h c+(3*(s-c))*k z) := by
  by_cases hne : c = s
  · subst s
    exact ⟨c,hc,by ring⟩
  let e := (g s-g c-(s-c)*(2*h c))/(3*(s-c)^2)
  let P (t : ℝ) := g t-g c-(t-c)*(2*h c)-3*(t-c)^2*e
  let Q (t : ℝ) := h t-h c-3*(t-c)*e
  have step (t : ℝ) : HasDerivAt (fun y : ℝ => y-c) 1 t := (hasDerivAt_id t).sub_const c
  have dp (t) (ht : t ∈ Icc l u) : HasDerivAt P (2*Q t) t := by
    dsimp [P,Q]
    apply ((((dg t ht).sub_const (g c)).sub ((step t).mul_const (2*h c))).sub
      ((((step t).pow 2).const_mul 3).mul_const e)).congr_deriv
    ring
  have dq (t) (ht : t ∈ Icc l u) : HasDerivAt Q (3*(k t-e)) t := by
    dsimp [Q]
    apply (((dh t ht).sub_const (h c)).sub (((step t).const_mul 3).mul_const e)).congr_deriv
    ring
  have Pc : P c = 0 := by simp [P]
  have Ps : P s = 0 := by
    dsimp [P,e]
    field_simp [sub_ne_zero.mpr (Ne.symm hne)] <;> ring
  obtain ⟨z,hz,nz,eqz⟩ := first_remainder hc hs hne dp
  have prodz : (s-c)*(2*Q z) = 0 := by simpa only [Pc,Ps,zero_add] using eqz.symm
  have Qz : Q z = 0 := by
    have h := (mul_eq_zero.mp prodz).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    linarith only [h]
  obtain ⟨w,hw,_,eqw⟩ := first_remainder hc hz nz.symm dq
  have Qc : Q c = 0 := by simp [Q]
  have prodw : (z-c)*(3*(k w-e)) = 0 := by simpa only [Qz,Qc,zero_add] using eqw.symm
  have kw : k w = e := by
    have h := (mul_eq_zero.mp prodw).resolve_left (sub_ne_zero.mpr nz)
    linarith only [h]
  refine ⟨w,hw,?_⟩
  rw [kw]
  dsimp [P] at Ps
  linarith only [Ps]

private theorem half_second_remainder {h k : ℝ → ℝ} {l u c s : ℝ}
    (hc : c ∈ Icc l u) (hs : s ∈ Icc l u)
    (dh : ∀ t ∈ Icc l u, HasDerivAt h (3*k t) t) :
    ∃ z ∈ Icc l u, 2*h s = 2*h c+(6*(s-c))*k z := by
  by_cases e : c = s
  · subst s
    exact ⟨c,hc,by ring⟩
  obtain ⟨z,hz,_,eq⟩ := first_remainder hc hs e dh
  exact ⟨z,hz,by rw [eq]; ring⟩

structure CellKey where
  node : Fin 96
  den : ℕ
  index : ℕ

def CellKey.domain (c : CellKey) : IntervalRat :=
  ⟨(c.index : ℚ)/c.den, ((c.index : ℚ)+1)/c.den,
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

def CellKey.midpoint (c : CellKey) : ℚ := ((c.index : ℚ)+1/2)/c.den

theorem CellKey.midpoint_mem (c : CellKey) : (c.midpoint : ℝ) ∈ c.domain := by
  constructor
  · apply Rat.cast_le.mpr
    change (c.index : ℚ)/c.den ≤ ((c.index : ℚ)+1/2)/c.den
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · apply Rat.cast_le.mpr
    change ((c.index : ℚ)+1/2)/c.den ≤ ((c.index : ℚ)+1)/c.den
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

structure CellData where
  center : Fin 6 → J IntervalRat
  wide : Fin 6 → J IntervalRat

/-- These jets have actual derivatives on a neighborhood of every point in the cut.
The endpoint regularity identifies their derivatives with ordinary real derivatives. -/
def CellData.Valid (data : CellData) (key : CellKey) : Prop :=
  ∀ k : Fin 6, ∃ j : ℝ → J ℝ,
    (∀ s, (j s).v = component (coefficients latticeModel s (Gauss.node key.node)) k) ∧
    (∀ s ∈ key.domain, ∀ᶠ t in nhds s, Smooth {t} j) ∧
    InJ (j key.midpoint) (data.center k) ∧
    (∀ s ∈ key.domain, InJ (j s) (data.wide k))

structure DerivativeBounds where
  v : IntervalRat
  d : IntervalRat
  dd : IntervalRat

/-- Intersect direct enclosures with Taylor enclosures on the actual radial slice. -/
def CellData.ranges (data : CellData) (key : CellKey) (slice : IntervalRat) (k : Fin 6) :
    DerivativeBounds :=
  let c := data.center k
  let w := data.wide k
  let δ := slice.sub (IntervalRat.singleton key.midpoint)
  let two := IntervalRat.singleton 2
  let three := IntervalRat.singleton 3
  let six := IntervalRat.singleton 6
  let h := boxes.mul two c.h
  ⟨narrow w.v (boxes.add c.v (boxes.mul δ (boxes.add c.d
      (boxes.mul δ (boxes.add c.h (boxes.mul δ w.k)))))),
    narrow w.d (boxes.add c.d (boxes.mul δ (boxes.add h (boxes.mul (boxes.mul three δ) w.k)))),
    narrow (boxes.mul two w.h) (boxes.add h (boxes.mul (boxes.mul six δ) w.k))⟩

noncomputable def physical (i : Fin 96) (k : Fin 6) (s : ℝ) : ℝ :=
  component (coefficients latticeModel s (Gauss.node i)) k

structure RangeValid (f : ℝ → ℝ) (s : ℝ) (b : DerivativeBounds) : Prop where
  v : f s ∈ b.v
  d : deriv f s ∈ b.d
  dd : deriv (deriv f) s ∈ b.dd
  first : HasDerivAt f (deriv f s) s
  second : HasDerivAt (deriv f) (deriv (deriv f) s) s

theorem CellData.ranges_valid {data : CellData} {key : CellKey} (valid : data.Valid key)
    {slice : IntervalRat} {s : ℝ} (hs : s ∈ slice) (hd : s ∈ key.domain) (k : Fin 6) :
    RangeValid (physical key.node k) s (data.ranges key slice k) := by
  obtain ⟨j,heq,localReg,atC,wide⟩ := valid k
  have smooth : Smooth key.domain.toSet j :=
    fun t ht => (Filter.Eventually.self_of_nhds (localReg t ht)) t (Set.mem_singleton t)
  have sc := key.midpoint_mem
  have hδ := IntervalRat.mem_sub hs (IntervalRat.mem_singleton key.midpoint)
  have hf (t) (ht : Smooth {t} j) : HasDerivAt (physical key.node k) (j t).d t := by
    rw [show physical key.node k = fun x => (j x).v from funext fun x => (heq x).symm]
    exact (ht t (Set.mem_singleton t)).1
  have hAt : Smooth {s} j := (localReg s hd).self_of_nhds
  have first := hf s hAt
  have leq : (fun x => (j x).d) =ᶠ[nhds s] deriv (physical key.node k) :=
    (localReg s hd).mono fun t ht => (hf t ht).deriv.symm
  have second := (smooth s hd).2.1.congr_of_eventuallyEq leq.symm
  refine ⟨?_,?_,?_,first.deriv.symm ▸ first,second.deriv.symm ▸ second⟩
  · change component (coefficients latticeModel s (Gauss.node key.node)) k ∈ _
    rw [← heq]
    obtain ⟨z,hz,e⟩ := cubic_remainder sc hd
      (fun t ht => (smooth t ht).1) (fun t ht => (smooth t ht).2.1)
      (fun t ht => (smooth t ht).2.2)
    apply narrow_mem (wide s hd).v
    rw [e]
    exact mem_badd atC.v (mem_bmul hδ (mem_badd atC.d
      (mem_bmul hδ (mem_badd atC.h (mem_bmul hδ (wide z hz).k)))))
  · rw [first.deriv]
    obtain ⟨z,hz,e⟩ := derivative_remainder sc hd (fun t ht => (smooth t ht).2.1)
      (fun t ht => (smooth t ht).2.2)
    apply narrow_mem (wide s hd).d
    rw [e]
    exact mem_badd atC.d (mem_bmul hδ (mem_badd
      (mem_bmul (IntervalRat.mem_singleton 2) atC.h)
      (mem_bmul (mem_bmul (IntervalRat.mem_singleton 3) hδ) (wide z hz).k)))
  · rw [second.deriv]
    obtain ⟨z,hz,e⟩ := half_second_remainder sc hd (fun t ht => (smooth t ht).2.2)
    have whole : (2:ℝ)*(j s).h ∈ boxes.mul (IntervalRat.singleton 2) (data.wide k).h := by
      simpa only [Rat.cast_ofNat] using mem_bmul (IntervalRat.mem_singleton 2) (wide s hd).h
    apply narrow_mem whole
    rw [e]
    simpa only [Rat.cast_ofNat] using mem_badd (mem_bmul (IntervalRat.mem_singleton 2) atC.h)
      (mem_bmul (mem_bmul (IntervalRat.mem_singleton 6) hδ) (wide z hz).k)

theorem CellData.eventually_derivatives {data : CellData} {key : CellKey}
    (valid : data.Valid key) {s : ℝ} (hs : s ∈ key.domain) (k : Fin 6) :
    ∀ᶠ t in nhds s, DifferentiableAt ℝ (physical key.node k) t ∧
      DifferentiableAt ℝ (deriv (physical key.node k)) t := by
  obtain ⟨j,heq,localReg,_,_⟩ := valid k
  have hf (t) (ht : Smooth {t} j) : HasDerivAt (physical key.node k) (j t).d t := by
    rw [show physical key.node k = fun x => (j x).v from funext fun x => (heq x).symm]
    exact (ht t (Set.mem_singleton t)).1
  filter_upwards [(eventually_eventually_nhds.2 (localReg s hs))] with t h
  have he : (fun x => (j x).d) =ᶠ[nhds t] deriv (physical key.node k) :=
    h.mono fun x hx => (hf x hx).deriv.symm
  have ht := h.self_of_nhds
  exact ⟨(hf t ht).differentiableAt,
    ((ht t (Set.mem_singleton t)).2.1.congr_of_eventuallyEq he.symm).differentiableAt⟩

end Smale7.Fast.Profile.ProfileJets
