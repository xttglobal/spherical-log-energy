/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialPhysical

namespace Smale7.Fast.Profile.PhysicalCells
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core Set

def guards (D : IntervalRat) : Bool :=
  (baseCode .edge).safe (inputBox D) && (baseCode .slope).safe (inputBox D) &&
    (baseCode .logRadius).safe (inputBox D)

def baseBounds (D : IntervalRat) : Base → J IntervalRat :=
  let init := sourceJet boxes (inputBox D)
  let edge := (baseCode .edge).jet boxes init
  let slope := (baseCode .slope).jet boxes init
  let logarithm := (baseCode .logRadius).jet boxes init
  fun b => match b with
    | .src a => init a
    | .edge => edge
    | .slope => slope
    | .logRadius => logarithm

noncomputable def baseJet (i : Fin 96) (b : Base) (s : ℝ) :=
  (baseCode b).jet reals (sourceJet reals (raw i s))

theorem base_sound (i : Fin 96) (D : IntervalRat) (ok : guards D=true) (b : Base) :
    Smooth D.toSet (baseJet i b) ∧ ∀ t∈D, InJ (baseJet i b t) (baseBounds D b) := by
  have s : (baseCode b).safe (inputBox D)=true := by
    rcases Bool.and_eq_true_iff.mp ok with ⟨pair,log⟩
    obtain ⟨edge,slope⟩ := Bool.and_eq_true_iff.mp pair
    cases b <;> first | rfl | exact edge | exact slope | exact log
  have h := Term.sound (D:=D.toSet) (fun a t => sourceJet reals (raw i t) a)
    (sourceJet boxes (inputBox D)) (source_reg D i) (fun a t ht => source_encl D i a ht)
    (baseCode b) (by simpa only [source_val] using s)
  cases b <;> exact h

def profileBounds (D : IntervalRat) (k : Fin 6) := (profileCode k).jet boxes (baseBounds D)
noncomputable def physicalJet (i : Fin 96) (k : Fin 6) (s : ℝ) :=
  (profileCode k).jet reals (fun b => baseJet i b s)

theorem profile_sound (i : Fin 96) (D : IntervalRat) (ok : guards D=true) (k : Fin 6) :
    Smooth D.toSet (physicalJet i k) ∧ ∀ t∈D, InJ (physicalJet i k t) (profileBounds D k) :=
  Term.sound _ _ (fun b => (base_sound i D ok b).1) (fun b => (base_sound i D ok b).2)
    (profileCode k) (Term.safe_of_polynomial (profile_polynomial k) _)

theorem physical_value (i : Fin 96) (k : Fin 6) (s : ℝ) : (physicalJet i k s).v=
    component (coefficients latticeModel s (Gauss.node i)) k := by
  simp only [physicalJet,Term.jet_val,baseJet,source_val,base_correct,profile_correct]

def cellOn (D : IntervalRat) (c : ℚ) : RadialCell :=
  let whole := profileBounds D
  let atCenter := profileBounds (IntervalRat.singleton c)
  ⟨D,c,fun k => (whole k).v,fun j k => ![(atCenter k).v,(atCenter k).d,(atCenter k).h,(whole k).k] j⟩

theorem cellOn_valid (D : IntervalRat) (c : ℚ) (hc : (c:ℝ)∈D) (ok : guards D=true)
    (mid : guards (IntervalRat.singleton c)=true) : (cellOn D c).Valid := by
  intro i s hs k
  let v := physicalJet i k
  have h := profile_sound i D ok k
  have atC := (profile_sound i (IntervalRat.singleton c) mid k).2 c (IntervalRat.mem_singleton c)
  obtain ⟨z,hz,remainder⟩ := cubic_remainder (f:=fun t => (v t).v) (g:=fun t => (v t).d)
    (h:=fun t => (v t).h) (k:=fun t => (v t).k) hc hs
    (fun t ht => (h.1 t ht).1) (fun t ht => (h.1 t ht).2.1) (fun t ht => (h.1 t ht).2.2)
  exact ⟨(physical_value i k s) ▸ (h.2 s hs).v,(v c).v,(v c).d,(v c).h,(v z).k,
    atC.v,atC.d,atC.h,(h.2 z hz).k,(physical_value i k s).symm.trans remainder⟩

def domain (r : ℕ) : IntervalRat :=
  ⟨(r:ℚ)/16,((r:ℚ)+1)/16,by linarith⟩
def center (r : ℕ) : ℚ := (2*(r:ℚ)+1)/32

theorem center_mem (r : ℕ) : ((center r:ℚ):ℝ)∈domain r := by
  change (((r:ℚ)/16:ℚ):ℝ)≤_ ∧ _≤((((r:ℚ)+1)/16:ℚ):ℝ)
  dsimp [center]; push_cast; constructor <;> linarith

/-- Index zero denotes [1/16, 2/16], and index six denotes [7/16, 8/16]. -/
def cell (j : Fin 7) : RadialCell := cellOn (domain (j.val+1)) (center (j.val+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cell4_valid : (cell 3).Valid :=
  cellOn_valid (domain 4) (center 4) (center_mem 4) (by decide +kernel) (by decide +kernel)

end Smale7.Fast.Profile.PhysicalCells

#print axioms Smale7.Fast.Profile.PhysicalCells.cell4_valid
