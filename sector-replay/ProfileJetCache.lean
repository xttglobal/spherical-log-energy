/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProfileJetTaylor
import ProfileJetRegularity
import PhasePolynomialTable

namespace Smale7.Fast.Profile.ProfileJets
open LeanCert.Core PhysicalCells PolynomialForm SphericalLogEnergy.Sector

def CellKey.point (key : CellKey) : IntervalRat := IntervalRat.singleton key.midpoint

def CellKey.check (key : CellKey) : Bool := guards key.domain && guards key.point

def roundJet (j : J IntervalRat) : J IntervalRat :=
  ⟨roundBox j.v,roundBox j.d,roundBox j.h,roundBox j.k⟩

theorem InJ.round {j : J ℝ} {b : J IntervalRat} (h : InJ j b) : InJ j (roundJet b) :=
  ⟨mem_roundBox h.v,mem_roundBox h.d,mem_roundBox h.h,mem_roundBox h.k⟩

def cellFrom (key : CellKey) (a : Phase IntervalRat) (center wide : Base → J IntervalRat) :
    CellData :=
  let c := evalBoundsWith center a degree key.point
  let w := evalBoundsWith wide a degree key.domain
  ⟨fun k => roundJet (c k),fun k => roundJet (w k)⟩

def cellWith (key : CellKey) (a : Phase IntervalRat) : CellData :=
  cellFrom key a (traceBounds key.point) (traceBounds key.domain)

def cell (key : CellKey) : CellData :=
  let phase := phaseRanges key.node
  cellWith key fun f k => (phase.get f) k

theorem cellWith_valid (key : CellKey) (check : key.check = true)
    {a : Phase IntervalRat} (hm : ∀ f n, physicalPhase key.node f n ∈ a f n) :
    (cellWith key a).Valid key := by
  obtain ⟨wide,center⟩ := Bool.and_eq_true_iff.mp check
  intro k
  have hc := (evalJet_sound key.node degree key.point center hm k).2
    (key.midpoint : ℝ) (IntervalRat.mem_singleton key.midpoint)
  have hw := (evalJet_sound key.node degree key.domain wide hm k).2
  refine ⟨evalJet key.node (physicalPhase key.node) degree k, ?_, ?_, ?_, ?_⟩
  · exact evalJet_physical key.node degree (natDegree_le key.node) k
  · exact fun _ h => evalJet_smooth_near key.node degree key.domain wide hm k h
  · exact InJ.round hc
  · exact fun s hs => InJ.round (hw s hs)

theorem cell_valid (key : CellKey) (check : key.check = true) : (cell key).Valid key :=
  cellWith_valid key check (coeff_mem key.node)

structure CertifiedCell where
  key : CellKey
  data : CellData
  valid : data.Valid key

def certifiedCell (key : CellKey) (check : key.check = true) : CertifiedCell :=
  ⟨key,cell key,cell_valid key check⟩

def jetContains (outer inner : J IntervalRat) : Bool :=
  encl outer.v inner.v && encl outer.d inner.d &&
  encl outer.h inner.h && encl outer.k inner.k

theorem jetContains_mem {outer inner : J IntervalRat} {r : J ℝ}
    (h : jetContains outer inner = true) (rInner : InJ r inner) : InJ r outer := by
  obtain ⟨⟨⟨hv,hd⟩,hh⟩,hk⟩ := by simpa only [jetContains,Bool.and_eq_true] using h
  exact ⟨encl_mem hv rInner.v,encl_mem hd rInner.d,encl_mem hh rInner.h,encl_mem hk rInner.k⟩

def CellData.contains (outer inner : CellData) : Bool :=
  decide (∀ k, jetContains (outer.center k) (inner.center k) = true
    ∧ jetContains (outer.wide k) (inner.wide k) = true)

theorem CellData.weaken {outer inner : CellData} {key : CellKey}
    (h : outer.contains inner = true) (hi : inner.Valid key) : outer.Valid key := by
  intro k
  obtain ⟨j,v,reg,c,w⟩ := hi k
  have check : ∀ k, jetContains (outer.center k) (inner.center k) = true
      ∧ jetContains (outer.wide k) (inner.wide k) = true := of_decide_eq_true h
  exact ⟨j,v,reg,jetContains_mem (check k).1 c,fun s hs => jetContains_mem (check k).2 (w s hs)⟩

/-- Compact cache encoding: signed integers times 2^(-60). -/
def fixedBox (lo hi : ℤ) : IntervalRat :=
  ⟨(min lo hi : ℤ)/denominator,(max lo hi : ℤ)/denominator,
    div_le_div_of_nonneg_right
      (by exact_mod_cast (min_le_left lo hi).trans (le_max_left lo hi))
      denominator_pos.le⟩

def decodeJet (values : Fin 8 → ℤ) : J IntervalRat :=
  ⟨fixedBox (values 0) (values 1),fixedBox (values 2) (values 3),
    fixedBox (values 4) (values 5),fixedBox (values 6) (values 7)⟩

def decodeCell (mid wide : Fin 6 → Fin 8 → ℤ) : CellData :=
  ⟨fun k => decodeJet (mid k),fun k => decodeJet (wide k)⟩

end Smale7.Fast.Profile.ProfileJets

#print axioms Smale7.Fast.Profile.ProfileJets.cell_valid
