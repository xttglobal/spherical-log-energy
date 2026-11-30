/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialApply
import Smale7.TightTrig

namespace Smale7.Fast.Profile
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core Real

/-- Scan an ordered list of cells and advance the left edge of the uncovered
radial interval. The low and high endpoints are included. -/
def coverCells (lo hi : ℚ) : List RadialCell → Bool
  | [] => false
  | c::cs =>
    if c.domain.lo ≤ lo ∧ lo ≤ c.domain.hi then
      decide (hi ≤ c.domain.hi) || coverCells c.domain.hi hi cs
    else coverCells lo hi cs

theorem coverCells_sound {cs : List RadialCell} {lo hi : ℚ}
    (hc : coverCells lo hi cs = true) {s : ℝ} (hlo : (lo:ℝ) ≤ s) (hhi : s ≤ hi) :
    ∃ c ∈ cs, s ∈ c.domain := by
  induction cs generalizing lo with
  | nil => simp [coverCells] at hc
  | cons c cs ih =>
    rw [coverCells] at hc
    split at hc
    next inc =>
      by_cases hh : s ≤ c.domain.hi
      · exact ⟨c,List.mem_cons_self, (Rat.cast_le.mpr inc.1).trans hlo,hh⟩
      · rcases Bool.or_eq_true_iff.mp hc with h|h
        · exact (hh (hhi.trans (Rat.cast_le.mpr (of_decide_eq_true h)))).elim
        · obtain ⟨b,hb,hs⟩ := ih h (le_of_not_ge hh)
          exact ⟨b,List.mem_cons_of_mem _ hb,hs⟩
    next =>
      obtain ⟨b,hb,hs⟩ := ih hc hlo
      exact ⟨b,List.mem_cons_of_mem _ hb,hs⟩

def sliceCheck (g : Geometry) (lo : ℚ) (c : RadialCell) : Bool :=
  decide (c.domain.hi < g.radius.lo ∨ g.radius.hi < c.domain.lo) ||
    decide (lo ≤ (outputRange (c.ranges (narrow g.radius c.domain))
      g.amplitude g.tangent).lo)

def batchCheck (g : Geometry) (lo : ℚ) (cs : List RadialCell) : Bool :=
  coverCells g.radius.lo g.radius.hi cs && cs.all (sliceCheck g lo)

theorem batch_lower {g : Geometry} {lo : ℚ} {cs : List RadialCell}
    (valid : ∀ c ∈ cs, c.Valid) (checks : batchCheck g lo cs = true)
    (i : Fin 96) (d m w : ℝ) (hs : (d/cos (m+w*Gauss.node i))^2 ∈ g.radius)
    (ha : 6*w/π ∈ g.amplitude) (ht : tan (m+w*Gauss.node i) ∈ g.tangent) :
    (lo:ℝ) ≤ latticeModel.integrand d m w (Gauss.node i) := by
  obtain ⟨cover,all⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨c,mem,hd⟩ := coverCells_sound cover hs.1 hs.2
  have check := List.all_eq_true.mp all c mem
  rcases Bool.or_eq_true_iff.mp check with no|good
  · rcases of_decide_eq_true no with l|r
    · exact ((not_lt.mpr (hs.1.trans hd.2)) (Rat.cast_lt.mpr l)).elim
    · exact ((not_lt.mpr (hd.1.trans hs.2)) (Rat.cast_lt.mpr r)).elim
  · rw [integrand_eq]
    have bound := output_mem (RadialCell.ranges_mem (valid c mem) (narrow_mem hs hd) hd i) ha ht
    exact (Rat.cast_le.mpr (of_decide_eq_true good)).trans bound.1

structure AngleRange where
  theta : IntervalRat
  sine : IntervalRat
  invCos : IntervalRat

def AngleRange.check (z : AngleRange) : Bool :=
  let C := Smale7.cosEndpoints z.theta 8
  encl z.sine (Smale7.sinEndpoints z.theta 8) && decide
    (0 < C.lo ∧ z.invCos.lo ≤ C.hi⁻¹ ∧ C.lo⁻¹ ≤ z.invCos.hi)

theorem AngleRange.mem {z : AngleRange} (h : z.check = true) {t : ℝ} (ht : t ∈ z.theta) :
    sin t ∈ z.sine ∧ (cos t)⁻¹ ∈ z.invCos := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hl,hh⟩ := of_decide_eq_true hc
  let C := Smale7.cosEndpoints z.theta 8
  have cm : cos t ∈ C := Smale7.cosEndpoints_mem _ _ _ ht
  have cl : 0 < (C.lo:ℝ) := by exact_mod_cast hp
  refine ⟨encl_mem hs (Smale7.sinEndpoints_mem _ _ _ ht),?_,?_⟩
  · exact (show (z.invCos.lo:ℝ) ≤ (C.hi:ℝ)⁻¹ by exact_mod_cast hl).trans
      (inv_anti₀ (cl.trans_le cm.1) cm.2)
  · exact (inv_anti₀ cl cm.1).trans (by exact_mod_cast hh)

def ordered (lo hi : ℚ) : IntervalRat :=
  if h : lo ≤ hi then ⟨lo,hi,h⟩ else default

theorem ordered_mem {lo hi : ℚ} {x : ℝ} (hl : (lo:ℝ) ≤ x) (hh : x ≤ hi) :
    x ∈ ordered lo hi := by
  have h := Rat.cast_le.mp (hl.trans hh)
  simpa [ordered,h,IntervalRat.mem_def] using And.intro hl hh

def actualNode (i : Fin 96) : IntervalRat :=
  ordered (Gauss.data[i.val]!).nodeLo (Gauss.data[i.val]!).nodeHi

def inversePi : IntervalRat := ⟨(3141593/1000000:ℚ)⁻¹,(3141592/1000000:ℚ)⁻¹,by norm_num⟩

theorem inversePi_mem : π⁻¹ ∈ inversePi := by
  simp only [IntervalRat.mem_def,inversePi,Rat.cast_inv,Rat.cast_div,Rat.cast_ofNat]
  constructor
  · apply inv_anti₀ pi_pos
    linarith [Real.pi_lt_d6]
  · apply inv_anti₀ (by norm_num)
    linarith [Real.pi_gt_d6]

def nodeCheck (g : Geometry) (z : AngleRange) (b : Box) (i : Fin 96) : Bool :=
  let M := ordered b.ml b.mh
  let W := ordered b.wl b.wh
  let D := ordered b.dl b.dh
  let len := D.mul z.invCos
  encl z.theta (M.add (W.mul (actualNode i))) && encl g.radius (len.mul len) &&
    encl g.amplitude ((W.scale 6).mul inversePi) && encl g.tangent (z.sine.mul z.invCos)

theorem nodeCheck_mem {g : Geometry} {z : AngleRange} {b : Box} {i : Fin 96}
    (hz : z.check = true) (hg : nodeCheck g z b i = true) {d m w : ℝ} (hx : b.Contains d m w) :
    (d/cos (m+w*Gauss.node i))^2 ∈ g.radius ∧ 6*w/π ∈ g.amplitude ∧
    tan (m+w*Gauss.node i) ∈ g.tangent := by
  obtain ⟨dl,dh,ml,mh,wl,wh⟩ := hx
  obtain ⟨⟨⟨angle,radius⟩,amp⟩,tan⟩ := Bool.and_eq_true_iff.mp hg |>.imp_left
    (fun hh => (Bool.and_eq_true_iff.mp hh).imp_left Bool.and_eq_true_iff.mp)
  have hm := ordered_mem ml mh
  have hw := ordered_mem wl wh
  have hn : Gauss.node i ∈ actualNode i := ordered_mem (Gauss.node_mem i).1 (Gauss.node_mem i).2
  obtain ⟨hs,hc⟩ := AngleRange.mem hz (encl_mem angle (IntervalRat.mem_add hm (IntervalRat.mem_mul hw hn)))
  have len := IntervalRat.mem_mul (ordered_mem dl dh) hc
  refine ⟨?_,?_,?_⟩
  · simpa only [pow_two,div_eq_mul_inv] using encl_mem radius (IntervalRat.mem_mul len len)
  · simpa only [div_eq_mul_inv,Rat.cast_ofNat] using encl_mem amp
      (IntervalRat.mem_mul (IntervalRat.mem_scale 6 hw) inversePi_mem)
  · simpa only [tan_eq_sin_div_cos,div_eq_mul_inv] using encl_mem tan (IntervalRat.mem_mul hs hc)

theorem batch_margin (b : Box) (cs : List RadialCell) (valid : ∀ c ∈ cs,c.Valid)
    (g : Fin 96 → Geometry) (z : Fin 96 → AngleRange) (lo : Fin 96 → ℚ)
    (angles : ∀ i, (z i).check = true) (geometry : ∀ i, nodeCheck (g i) (z i) b i = true)
    (slices : ∀ i, batchCheck (g i) (lo i) cs = true) {target : ℚ}
    (total : marginCheck b lo target = true) (x : Fin 3 → ℝ)
    (hx : b.Contains (x 0) (x 1) (x 2)) : (target:ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  apply margin b lo target total x hx
  intro i
  obtain ⟨hs,ha,ht⟩ := nodeCheck_mem (angles i) (geometry i) hx
  exact batch_lower valid (slices i) i _ _ _ hs ha ht

end Smale7.Fast.Profile
#print axioms Smale7.Fast.Profile.batch_margin
