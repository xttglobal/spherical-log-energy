/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialCell
import FastPhysical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Smale7.Fast.Profile
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core Real

def narrow (a b : IntervalRat) : IntervalRat := (a.intersect b).getD a

theorem narrow_mem {a b : IntervalRat} {x : ℝ} (ha : x ∈ a) (hb : x ∈ b) : x ∈ narrow a b := by
  obtain ⟨z,h,hz⟩ := IntervalRat.mem_intersect ha hb
  simpa [narrow,h] using hz

def encl (a b : IntervalRat) : Bool := decide (a.lo ≤ b.lo ∧ b.hi ≤ a.hi)

theorem encl_mem {a b : IntervalRat} {x : ℝ} (h : encl a b = true) (hx : x ∈ b) : x ∈ a := by
  obtain ⟨hl,hh⟩ := of_decide_eq_true h
  exact ⟨(Rat.cast_le.mpr hl).trans hx.1,hx.2.trans (Rat.cast_le.mpr hh)⟩

/-- The physical proof may return tighter bounds than the rectangular packet
used for archive arithmetic. Both cells must have the same Taylor center. -/
def RadialCell.refines (a b : RadialCell) : Prop :=
  encl a.domain b.domain = true ∧ a.center = b.center ∧
    (∀ k,encl (b.wide k) (a.wide k) = true) ∧
    ∀ j k,encl (b.jet j k) (a.jet j k) = true

instance (a b : RadialCell) : Decidable (a.refines b) := by unfold RadialCell.refines; infer_instance

theorem RadialCell.weaken {a b : RadialCell} (ha : a.Valid) (h : a.refines b) : b.Valid := by
  intro i s hs k
  obtain ⟨domain,center,wide,jets⟩ := h
  obtain ⟨hw,y₀,y₁,y₂,e,h₀,h₁,h₂,he,eqn⟩ := ha i s (encl_mem domain hs) k
  exact ⟨encl_mem (wide k) hw,y₀,y₁,y₂,e,encl_mem (jets 0 k) h₀,encl_mem (jets 1 k) h₁,
    encl_mem (jets 2 k) h₂,encl_mem (jets 3 k) he,by simpa [center] using eqn⟩

def RadialCell.ranges (c : RadialCell) (radius : IntervalRat) (k : Fin 6) : IntervalRat :=
  let d := radius.sub (.singleton c.center)
  narrow (c.wide k) ((c.jet 0 k).add (d.mul ((c.jet 1 k).add
    (d.mul ((c.jet 2 k).add (d.mul (c.jet 3 k)))))))

theorem RadialCell.ranges_mem {c : RadialCell} (hc : c.Valid) {radius : IntervalRat}
    {s : ℝ} (hs : s ∈ radius) (hd : s ∈ c.domain) (i : Fin 96) (k : Fin 6) :
    component (coefficients latticeModel s (Gauss.node i)) k ∈ c.ranges radius k := by
  obtain ⟨wide,y₀,y₁,y₂,e,h₀,h₁,h₂,he,eqn⟩ := hc i s hd k
  apply narrow_mem wide
  rw [eqn]
  have h := IntervalRat.mem_sub hs (IntervalRat.mem_singleton c.center)
  exact IntervalRat.mem_add h₀ (IntervalRat.mem_mul h (IntervalRat.mem_add h₁
    (IntervalRat.mem_mul h (IntervalRat.mem_add h₂ (IntervalRat.mem_mul h he)))))

def invEightPi : IntervalRat :=
  ⟨(8*(3141593/1000000:ℚ))⁻¹,(8*(3141592/1000000:ℚ))⁻¹,by norm_num⟩

def outputRange (p : Fin 6 → IntervalRat) (a t : IntervalRat) : IntervalRat :=
  let a2 := a.mul a
  let h := t.mul ((p 4).add (a2.mul (p 5)))
  ((((p 0).sub (a2.mul (p 1))).sub ((a2.mul a2).mul (p 2))).sub ((a.mul h).mul (p 3))).sub
    ((h.mul h).mul invEightPi)

theorem output_mem {p : Coefficients} {B : Fin 6 → IntervalRat} {a t : ℝ} {A T : IntervalRat}
    (hp : ∀ k,component p k ∈ B k) (ha : a ∈ A) (ht : t ∈ T) :
    evaluate p a t ∈ outputRange B A T := by
  have hπ : (8*π)⁻¹ ∈ invEightPi := by
    simp only [IntervalRat.mem_def,invEightPi,Rat.cast_inv,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
    constructor
    · apply inv_anti₀ (by positivity)
      nlinarith [Real.pi_lt_d6]
    · apply inv_anti₀ (by norm_num)
      nlinarith [Real.pi_gt_d6]
  have hA := IntervalRat.mem_mul ha ha
  have hH := IntervalRat.mem_mul ht (IntervalRat.mem_add (hp 4) (IntervalRat.mem_mul hA (hp 5)))
  have res := IntervalRat.mem_sub (IntervalRat.mem_sub (IntervalRat.mem_sub
    (IntervalRat.mem_sub (hp 0) (IntervalRat.mem_mul hA (hp 1)))
    (IntervalRat.mem_mul (IntervalRat.mem_mul hA hA) (hp 2)))
    (IntervalRat.mem_mul (IntervalRat.mem_mul ha hH) (hp 3)))
    (IntervalRat.mem_mul (IntervalRat.mem_mul hH hH) hπ)
  let h := t*(component p 4 + a*a*component p 5)
  have equal : evaluate p a t = component p 0 - a*a*component p 1 -
      (a*a)*(a*a)*component p 2 - a*h*component p 3 - (h*h)*(8*π)⁻¹ := by
    simp [evaluate,component,h,div_eq_mul_inv] <;> ring
  rw [equal]
  exact res

structure Geometry where
  radius : IntervalRat
  amplitude : IntervalRat
  tangent : IntervalRat

def Geometry.check (g : Geometry) (b : Box) : Bool :=
  let θ := b.mh+b.wh
  let c := 1-θ^2/2
  decide (0 ≤ b.dl ∧ 0 ≤ b.ml ∧ 0 ≤ b.wl ∧ 0 < c ∧
    g.radius.lo ≤ b.dl^2 ∧ (b.dh/c)^2 ≤ g.radius.hi ∧
    g.amplitude.lo ≤ 3*b.wl/2 ∧ 2*b.wh ≤ g.amplitude.hi ∧
    g.tangent.lo ≤ -(θ/c) ∧ θ/c ≤ g.tangent.hi)

theorem Geometry.mem {g : Geometry} {b : Box} (h : g.check b = true) {d m w : ℝ}
    (hx : b.Contains d m w) (i : Fin 96) :
    (d/cos (m+w*Gauss.node i))^2 ∈ g.radius ∧ 6*w/π ∈ g.amplitude ∧
    tan (m+w*Gauss.node i) ∈ g.tangent := by
  obtain ⟨dl,dh,ml,mh,wl,wh⟩ := hx
  obtain ⟨hd,hm,hw,hc,hsl,hsh,hal,hah,htl,hth⟩ := of_decide_eq_true h
  let cap : ℝ := b.mh+b.wh
  let c : ℝ := 1-cap^2/2
  let θ := m+w*Gauss.node i
  have hd' : 0 ≤ (b.dl:ℝ) := by exact_mod_cast hd
  have hm' : 0 ≤ m := (show 0 ≤ (b.ml:ℝ) by exact_mod_cast hm).trans ml
  have hw' : 0 ≤ w := (show 0 ≤ (b.wl:ℝ) by exact_mod_cast hw).trans wl
  have hc' : 0 < c := by dsimp [c,cap]; exact_mod_cast hc
  have hu : |Gauss.node i| ≤ 1 := abs_le.mpr (Gauss.node_in_unit_interval i)
  have angle : |θ| ≤ cap := calc
    |θ| ≤ |m|+|w*Gauss.node i| := abs_add_le ..
    _ ≤ cap := by
      rw [abs_of_nonneg hm',abs_mul,abs_of_nonneg hw']
      exact add_le_add mh ((mul_le_of_le_one_right hw' hu).trans wh)
  have hcos : c ≤ cos θ := by
    have sq : θ^2 ≤ cap^2 := sq_le_sq' (abs_le.mp angle).1 (abs_le.mp angle).2
    dsimp [c]; nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have cp := hc'.trans_le hcos
  have rlo : (b.dl:ℝ) ≤ d/cos θ := dl.trans ((le_div_iff₀ cp).mpr
    (mul_le_of_le_one_right (hd'.trans dl) (cos_le_one θ)))
  have rhi : d/cos θ ≤ (b.dh:ℝ)/c :=
    div_le_div₀ (hd'.trans (dl.trans dh)) dh hc' hcos
  have ts : |tan θ| ≤ cap/c := by
    rw [tan_eq_sin_div_cos,abs_div,abs_of_pos cp]
    exact div_le_div₀ ((abs_nonneg θ).trans angle) (Real.abs_sin_le_abs.trans angle) hc' hcos
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (show (g.radius.lo:ℝ) ≤ (b.dl:ℝ)^2 by exact_mod_cast hsl).trans
      (pow_le_pow_left₀ hd' rlo 2)
  · apply (pow_le_pow_left₀ (hd'.trans rlo) rhi 2).trans
    dsimp [c,cap]; exact_mod_cast hsh
  · apply (show (g.amplitude.lo:ℝ) ≤ 3*(b.wl:ℝ)/2 by exact_mod_cast hal).trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left wl (by norm_num : (0:ℝ)≤3)) (by norm_num : (0:ℝ)≤2)).trans
    rw [le_div_iff₀ pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le hw']
  · apply le_trans _ (show 2*(b.wh:ℝ) ≤ g.amplitude.hi by exact_mod_cast hah)
    apply le_trans _ (mul_le_mul_of_nonneg_left wh (by norm_num : (0:ℝ)≤2))
    rw [div_le_iff₀ pi_pos]; nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hw']
  · apply le_trans _ (abs_le.mp ts).1
    dsimp [c,cap]; exact_mod_cast htl
  · apply (abs_le.mp ts).2.trans
    dsimp [c,cap]; exact_mod_cast hth

theorem cell_integrand {c : RadialCell} (hc : c.Valid) {g : Geometry} {b : Box}
    (hg : g.check b = true) (inc : encl c.domain g.radius = true) {d m w : ℝ}
    (hx : b.Contains d m w) (i : Fin 96) :
    latticeModel.integrand d m w (Gauss.node i) ∈ outputRange (c.ranges g.radius) g.amplitude g.tangent := by
  obtain ⟨hs,ha,ht⟩ := Geometry.mem hg hx i
  rw [integrand_eq]
  exact output_mem (RadialCell.ranges_mem hc hs (encl_mem inc hs) i) ha ht

def commonCheck (b : Box) (lo : ℚ) : Bool :=
  decide (0 ≤ b.wl ∧ (1/10000000000:ℚ) <
    (if 0 ≤ lo then b.wl else b.wh)*(2*lo)-Archive.sector_gammaBounds.hi)

theorem uniform_margin {b : Box} {lo : ℚ} (h : commonCheck b lo = true)
    {d m w : ℝ} (hx : b.Contains d m w)
    (hi : ∀ i : Fin 96, (lo:ℝ) ≤ latticeModel.integrand d m w (Gauss.node i)) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w := by
  obtain ⟨hw,hm⟩ := of_decide_eq_true h
  obtain ⟨_,_,_,_,wl,wh⟩ := hx
  have sum : 2*(lo:ℝ) ≤ ∑ i, Gauss.weight i*latticeModel.integrand d m w (Gauss.node i) := by
    rw [← Gauss.sum_weights,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (Gauss.weight_pos i).le
  have lower : ((if 0 ≤ lo then b.wl else b.wh : ℚ):ℝ)*(2*(lo:ℝ)) ≤ w*(2*lo) := by
    split_ifs with hl
    · exact mul_le_mul_of_nonneg_right wl
        (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hl))
    · exact mul_le_mul_of_nonpos_right wh
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Rat.cast_nonpos.mpr (le_of_not_ge hl)))
  have hw' := (show (0:ℝ)≤b.wl by exact_mod_cast hw).trans wl
  have hm' : (1/10000000000:ℝ) < ((if 0 ≤ lo then b.wl else b.wh : ℚ):ℝ)*
      (2*(lo:ℝ))-(Archive.sector_gammaBounds.hi:ℝ) := by
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr hm
  exact hm'.trans_le (sub_le_sub (lower.trans (mul_le_mul_of_nonneg_left sum hw'))
    physicalCalibrationEnclosures.gamma.2)

theorem oneCell_margin {c : RadialCell} (hc : c.Valid) {g : Geometry} {b : Box}
    (hg : g.check b = true) (inc : encl c.domain g.radius = true)
    (hm : commonCheck b (outputRange (c.ranges g.radius) g.amplitude g.tangent).lo = true)
    {d m w : ℝ} (hx : b.Contains d m w) :
    (1/10000000000:ℝ) < latticeModel.finiteAction d m w :=
  uniform_margin hm hx fun i => (cell_integrand hc hg inc hx i).1

end Smale7.Fast.Profile
#print axioms Smale7.Fast.Profile.oneCell_margin
