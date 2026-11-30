/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialDomains

namespace Smale7.Fast.Profile.ProfileJets
open LeanCert.Core PhysicalCells
open SphericalLogEnergy SphericalLogEnergy.Sector

/-- At the precision needed for physical margins, the reduced logarithm uses
36 terms in the degree bound. The three derivative entries still use RadialJet. -/
def tightLog (a : J IntervalRat) : J IntervalRat :=
  let j := boxes.logarithm a
  {j with v := roundBox (IntervalRat.logComputable a.v 36)}

theorem tightLog_mem {a : J IntervalRat} {x : J ℝ} (h : InJ x a) (hp : 0 < a.v.lo) :
    InJ (reals.logarithm x) (tightLog a) :=
  let h' := h.log hp
  ⟨mem_roundBox (IntervalRat.mem_logComputable h.v hp 36), h'.d, h'.h, h'.k⟩

def edgeProduct (s : Term Source) : Term Source :=
  let c := Term.hornerCode (fun j => Term.var (.cc j)) (s-Term.var .distance) 0 12
  c*Term.hornerCode (fun j => Term.var (.sc j)) (Term.pow c 2) 0 8

def edgeRatio : Term Source :=
  edgeProduct (Term.var .radius)*(edgeProduct (Term.var .vertex)).inv

def edgeTail : Term Source :=
  Term.var .piValue*(Term.var .radius-Term.var .vertex)

theorem edgeCode_eq : baseCode .edge = -edgeRatio.log + edgeTail := rfl

def traceBounds (D : IntervalRat) : Base → J IntervalRat :=
  let src := sourceJet boxes (inputBox D)
  let edge := boxes.plus (boxes.minus (tightLog (edgeRatio.jet boxes src)))
    (edgeTail.jet boxes src)
  let slope := (baseCode .slope).jet boxes src
  let logRadius := tightLog (src .radius)
  fun
    | .src a => src a
    | .edge => edge
    | .slope => slope
    | .logRadius => logRadius

theorem traceBounds_mem (i : Fin 96) (D : IntervalRat) (ok : guards D = true)
    (b : Base) {s : ℝ} (hs : s ∈ D) : InJ (baseJet i b s) (traceBounds D b) := by
  cases b with
  | src a => exact source_encl D i a hs
  | slope => exact (base_sound i D ok .slope).2 s hs
  | logRadius =>
    have h := (Bool.and_eq_true_iff.mp ok).2
    have hp : 0 < D.lo := by
      change (true && decide (0 < D.lo)) = true at h
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    exact tightLog_mem (source_encl D i .radius hs) hp
  | edge =>
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    rw [edgeCode_eq] at h
    have h' : edgeRatio.log.safe (inputBox D) = true :=
      (Bool.and_eq_true_iff.mp h).1
    have ⟨hr,hpos⟩ := Bool.and_eq_true_iff.mp h'
    let m (a : Source) (r : ℝ) := sourceJet reals (raw i r) a
    let B := sourceJet boxes (inputBox D)
    have f (e : Term Source) (he : e.safe (inputBox D) = true) :
        InJ (e.jet reals (fun a => m a s)) (e.jet boxes B) :=
      (Term.sound (D := D.toSet) m B (source_reg D i)
        (fun a _ ht => source_encl D i a ht) e (by simpa only [B,source_val] using he)).2 s hs
    have pos : 0 < (edgeRatio.jet boxes B).v.lo := by
      simp only [B,Term.jet_val,source_val]
      exact of_decide_eq_true hpos
    rw [baseJet,edgeCode_eq]
    exact ((tightLog_mem (f _ hr) pos).neg).add (f _ rfl)

end Smale7.Fast.Profile.ProfileJets
