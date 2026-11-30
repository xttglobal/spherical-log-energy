/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FrozenGeometry
import PartitionPackets
import ProfileJetCache
import RadialParamAction

namespace Smale7.Fast.Profile.Frozen
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core PhysicalCells Real
open ProfileJets (CertifiedCell)
open Param (Jet Point)

def cellRegion (c : CertifiedCell) : RadialCell :=
  ⟨c.key.domain, c.key.midpoint, fun _ => default, fun _ _ => default⟩

def nodeCover (b : SphericalLogEnergy.Sector.Box) (i : Fin 96) (cells : List CertifiedCell) : Bool :=
  geometryGuard b i &&
    cells.all (fun c => c.key.node == i) &&
    coverCells (radiusInterval b i).lo (radiusInterval b i).hi (cells.map cellRegion)

theorem nodeCover_mem {b : SphericalLogEnergy.Sector.Box} {i : Fin 96}
    {cells : List CertifiedCell} (h : nodeCover b i cells = true) {s : ℝ}
    (hs : s ∈ radiusInterval b i) :
    ∃ c ∈ cells, c.key.node = i ∧ s ∈ c.key.domain := by
  obtain ⟨checks,cover⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,nodes⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨r,hr,hs'⟩ := coverCells_sound cover hs.1 hs.2
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact ⟨c,hc,beq_iff_eq.mp (List.all_eq_true.mp nodes c hc),hs'⟩

def coefficientsOn (c : CertifiedCell) (S : IntervalRat) (k : Fin 6) :
    Param.CoefficientJet IntervalRat :=
  let a := c.data.ranges c.key S k
  ⟨a.v,a.d,a.dd⟩

def sliceJet (b : SphericalLogEnergy.Sector.Box) (i : Fin 96) (c : CertifiedCell) :
    Jet IntervalRat :=
  let S := narrow (radiusInterval b i) c.key.domain
  Param.nodeIntervalJet (fun I => I.pow 2) (boxW b) (actualNode i)
    (tangentInterval b i) S (inverseBox (boxD b)) widthScale energyScale
    (coefficientsOn c S)

def joinJet (J K : Jet IntervalRat) : Jet IntervalRat :=
  ⟨J.value.hull K.value, fun i => (J.grad i).hull (K.grad i),
    fun i j => (J.hess i j).hull (K.hess i j)⟩

theorem joinJet_left {J K : Jet IntervalRat} {p : Jet ℝ} (h : J.Contains p) :
    (joinJet J K).Contains p :=
  ⟨IntervalRat.mem_hull_left h.1, fun i => IntervalRat.mem_hull_left (h.2.1 i),
    fun i j => IntervalRat.mem_hull_left (h.2.2 i j)⟩

theorem joinJet_right {J K : Jet IntervalRat} {p : Jet ℝ} (h : K.Contains p) :
    (joinJet J K).Contains p :=
  ⟨IntervalRat.mem_hull_right h.1, fun i => IntervalRat.mem_hull_right (h.2.1 i),
    fun i j => IntervalRat.mem_hull_right (h.2.2 i j)⟩

def aggregate (f : CertifiedCell → Jet IntervalRat) : List CertifiedCell → Jet IntervalRat
  | [] => Jet.const default default
  | [c] => f c
  | c::q::qs => joinJet (f c) (aggregate f (q::qs))

theorem aggregate_mem {f : CertifiedCell → Jet IntervalRat} {cells : List CertifiedCell}
    {c : CertifiedCell} (hc : c ∈ cells) {p : Jet ℝ} (h : (f c).Contains p) :
    (aggregate f cells).Contains p := by
  induction cells with
  | nil => simp at hc
  | cons k rest ih =>
    cases rest with
    | nil =>
      have eq : c = k := by simpa using hc
      subst c
      exact h
    | cons q qs =>
      rcases List.mem_cons.mp hc with eq | hr
      · subst c
        exact joinJet_left h
      · exact joinJet_right (ih hr)

abbrev Cache := Fin 96 → List CertifiedCell

def packetJet (b : SphericalLogEnergy.Sector.Box) (cache : Cache) : Jet IntervalRat :=
  Param.boxJet (boxW b) actionShift physicalWeight fun i => aggregate (sliceJet b i) (cache i)

theorem nodeJet_mem {b : SphericalLogEnergy.Sector.Box} {cells : List CertifiedCell} {i : Fin 96}
    (h : nodeCover b i cells = true)
    {p : Point} (hp : b.Contains (p 0) (p 1) (p 2)) :
    (aggregate (sliceJet b i) cells).Contains (Param.nodeJet latticeModel (Gauss.node i) p) ∧
    p 0 ≠ 0 ∧ cos (Param.angle (Gauss.node i) p) ≠ 0 ∧
    Param.RadialRegularAt latticeModel (Gauss.node i) (Param.radius (Gauss.node i) p) := by
    have guard : geometryGuard b i = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    obtain ⟨hd,hcos,hw,hu,invD,rs,ts⟩ := geometryInterval_mem guard hp
    obtain ⟨c,hc,hn,hs⟩ := nodeCover_mem h rs
    have sample (k : Fin 6) :=
      ProfileJets.CellData.ranges_valid c.valid (narrow_mem rs hs) hs k
    have localJet := Param.nodeIntervalJet_contains (sq := fun I => I.pow 2)
      (P := latticeModel) (C := coefficientsOn c (narrow (radiusInterval b i) c.key.domain))
      (fun hi => IntervalRat.mem_pow hi 2)
      hw hu ts (narrow_mem rs hs) invD widthScale_mem energyScale_mem
      (fun k => by
        have h := sample k
        rw [hn] at h
        exact ⟨h.v,h.d,h.dd⟩)
    refine ⟨aggregate_mem hc (by simpa only [sliceJet,hn] using localJet),hd,hcos,?_⟩
    intro k
    have r := sample k
    rw [hn] at r
    exact ⟨r.first.differentiableAt, r.second.differentiableAt⟩

theorem packetJet_mem {b : SphericalLogEnergy.Sector.Box} {cache : Cache}
    (checked : ∀ i, nodeCover b i (cache i) = true)
    {p : Point} (hp : b.Contains (p 0) (p 1) (p 2)) :
    (packetJet b cache).Contains (Param.actionJet latticeModel p) ∧
      Param.ActionRegularAt latticeModel p := by
  have each (i : Fin 96) := nodeJet_mem (checked i) hp
  have hw : p 2 ∈ boxW b := ordered_mem hp.2.2.2.2.1 hp.2.2.2.2.2
  exact ⟨Param.boxJet_contains hw actionShift_mem physicalWeight_mem (fun i => (each i).1),
    (each 0).2.1,fun i => (each i).2.2⟩

theorem valueMargin {b : SphericalLogEnergy.Sector.Box} {cache : Cache}
    (checks : ∀ i, nodeCover b i (cache i) = true)
    (pass : decide ((1/10000000000:ℚ) < (packetJet b cache).value.lo) = true) : BoxMargin b := by
  intro d m w hx
  let p : Point := ![d,m,w]
  have enclosure := (packetJet_mem checks (p := p) hx).1.1.1
  rw [Param.actionJet_value] at enclosure
  have lt : (1/10000000000:ℝ) < ((packetJet b cache).value.lo:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true pass)
  exact lt.trans_le enclosure

def nodeLowerCheck (b : SphericalLogEnergy.Sector.Box) (i : Fin 96)
    (cells : List CertifiedCell) (lo : ℚ) : Bool :=
  decide (lo ≤ (aggregate (sliceJet b i) cells).value.lo)

/-- Staging a single lower endpoint per phase keeps the final sum independent
of the interval proof of each node. -/
theorem valueMarginFromNodes {b : SphericalLogEnergy.Sector.Box} {cache : Cache} {lo : Fin 96 → ℚ}
    (checks : ∀ i, nodeCover b i (cache i) = true)
    (nodes : ∀ i, nodeLowerCheck b i (cache i) (lo i) = true)
    (total : marginCheck b lo (10000001/100000000000000000) = true) : BoxMargin b := by
  intro d m w hx
  let p : Point := ![d,m,w]
  have bound (i : Fin 96) : (lo i:ℝ) ≤ latticeModel.integrand d m w (Gauss.node i) := by
    have h := (nodeJet_mem (checks i) (p := p) hx).1.1.1
    rw [Param.nodeJet_value] at h
    exact (Rat.cast_le.mpr (of_decide_eq_true (nodes i))).trans h
  exact lt_of_lt_of_le (by norm_num) (margin b lo (10000001/100000000000000000) total p hx bound)

def jetCheck (outer inner : Jet IntervalRat) : Bool :=
  encl outer.value inner.value &&
    decide (∀ i : Fin 3, encl (outer.grad i) (inner.grad i) = true) &&
    decide (∀ i j : Fin 3, encl (outer.hess i j) (inner.hess i j) = true)

theorem jetCheck_mem {outer inner : Jet IntervalRat} (h : jetCheck outer inner = true)
    {p : Jet ℝ} (hp : inner.Contains p) : outer.Contains p := by
  obtain ⟨hg,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hv,hg⟩ := Bool.and_eq_true_iff.mp hg
  exact ⟨encl_mem hv hp.1,fun i => encl_mem (of_decide_eq_true hg i) (hp.2.1 i),
    fun i j => encl_mem (of_decide_eq_true hh i j) (hp.2.2 i j)⟩

def stagedPacketJet (b : SphericalLogEnergy.Sector.Box) (summary : Fin 96 → Jet IntervalRat) :
    Jet IntervalRat := Param.boxJet (boxW b) actionShift physicalWeight summary

def PacketValid (b : SphericalLogEnergy.Sector.Box) (J : Jet IntervalRat) : Prop :=
  ∀ p : Point, b.Contains (p 0) (p 1) (p 2) →
    J.Contains (Param.actionJet latticeModel p) ∧ Param.ActionRegularAt latticeModel p

theorem stagedPacket_mem {b : SphericalLogEnergy.Sector.Box} {cache : Cache}
    {summary : Fin 96 → Jet IntervalRat}
    (checks : ∀ i, nodeCover b i (cache i) = true)
    (stages : ∀ i, jetCheck (summary i) (aggregate (sliceJet b i) (cache i)) = true) :
    PacketValid b (stagedPacketJet b summary) := by
  intro p hp
  have hw : p 2 ∈ boxW b := ordered_mem hp.2.2.2.2.1 hp.2.2.2.2.2
  refine ⟨Param.boxJet_contains hw actionShift_mem physicalWeight_mem ?_,
    (packetJet_mem checks hp).2⟩
  intro i
  exact jetCheck_mem (stages i) (nodeJet_mem (checks i) hp).1

/-- Ten rational projections for each node are sufficient for the symmetric jet.
The serialized stage lists both orders so that each check remains local. -/
def unpackStage (data : Fin 13 → Int × Int) : Jet IntervalRat :=
  let v := fun i : Fin 13 => ordered ((data i).1/(2^54:ℚ)) ((data i).2/(2^54:ℚ))
  ⟨v 0,fun i => v ⟨i.val+1,by omega⟩,fun i j => v ⟨4+3*i.val+j.val,by omega⟩⟩

end Smale7.Fast.Profile.Frozen
