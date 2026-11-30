/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProfileJetCore

namespace Smale7.Fast.Profile.ProfileJets
open LeanCert.Core PhysicalCells Filter Set

private theorem Term.smooth_near {ι : Type} {D : IntervalRat}
    (m : ι → ℝ → J ℝ) (b : ι → J IntervalRat)
    (atPoint : ∀ i, Smooth D.toSet (m i))
    (encl : ∀ i t, t ∈ D → InJ (m i t) (b i))
    (e : Term ι) (safeE : e.safe (fun i => (b i).v) = true)
    {s : ℝ} (hs : s ∈ D) (reg : ∀ i, ∀ᶠ t in nhds s, Smooth {t} (m i)) :
    ∀ᶠ t in nhds s, Smooth {t} (fun x => e.jet reals (fun i => m i x)) := by
  induction e with
  | var i => exact reg i
  | rat q => exact .of_forall fun t => smooth_lift {t} _
  | add a b' ha hb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp safeE
    filter_upwards [ha sa, hb sb] with t h₁ h₂ using h₁.add h₂
  | neg a ha =>
    exact (ha safeE).mono fun _ h => h.neg
  | mul a b' ha hb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp safeE
    filter_upwards [ha sa, hb sb] with t h₁ h₂ using h₁.mul h₂
  | inv a ha | log a ha =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp safeE
    obtain ⟨ra,ea⟩ := PhysicalCells.Term.sound m b atPoint encl a sa
    have pos : 0 < (a.jet boxes b).v.lo := by
      simpa only [PhysicalCells.Term.jet_val] using of_decide_eq_true sb
    have nz : (a.jet reals (fun i => m i s)).v ≠ 0 :=
      (lt_of_lt_of_le (show (0:ℝ) < ((a.jet boxes b).v.lo:ℝ) by exact_mod_cast pos)
        (ea s hs).v.1).ne'
    have near := (ra s hs).1.continuousAt.eventually_ne nz
    filter_upwards [ha sa, near] with t ht hn
    have hn' : ∀ x ∈ ({t} : Set ℝ), (a.jet reals (fun i => m i x)).v ≠ 0 := by
      intro x hx
      simpa [Set.mem_singleton_iff.mp hx] using hn
    first | exact ht.inv hn' | exact ht.log hn'

private theorem source_smooth_near (i : Fin 96) (a : Source) (s : ℝ) :
    ∀ᶠ t in nhds s, Smooth {t} (fun x => sourceJet reals (raw i x) a) := by
  apply Filter.Eventually.of_forall
  intro t
  cases a <;> first | exact smooth_input _ | exact smooth_lift _ _

private theorem base_smooth_near (i : Fin 96) (D : IntervalRat) (ok : guards D = true)
    (b : Base) {s : ℝ} (hs : s ∈ D) : ∀ᶠ t in nhds s, Smooth {t} (baseJet i b) := by
  obtain ⟨pair,log⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨edge,slope⟩ := Bool.and_eq_true_iff.mp pair
  have sa : (baseCode b).safe (inputBox D) = true := by
    cases b <;> first | rfl | exact edge | exact slope | exact log
  exact Term.smooth_near (fun a t => sourceJet reals (raw i t) a)
    (sourceJet boxes (inputBox D)) (source_reg D i) (fun a t ht => source_encl D i a ht)
    (baseCode b) (by simpa only [source_val] using sa) hs (fun a => source_smooth_near i a s)

theorem evalJet_smooth_near (i : Fin 96) {p : Phase ℝ} {a : Phase IntervalRat}
    (d : Fin 9 → ℕ) (D : IntervalRat) (ok : guards D = true)
    (hm : ∀ f j, p f j ∈ a f j) (k : Fin 6) {s : ℝ} (hs : s ∈ D) :
    ∀ᶠ t in nhds s, Smooth {t} (evalJet i p d k) := by
  refine Term.smooth_near (fun x t => phaseJet i p d t x) (phaseBounds a d D) ?atPoint ?encl
    (formula k) (PhysicalCells.Term.safe_of_polynomial (formula_polynomial k) _) hs ?reg
  case atPoint =>
    intro x
    cases x with
    | base b => exact (base_sound i D ok b).1
    | poly f => exact hornerJet_smooth (((smooth_input D.toSet).mul (smooth_input _)).mul
        (smooth_input _)) (p f) 0 (d f)
  case encl =>
    intro x t ht
    cases x with
    | base b => exact traceBounds_mem i D ok b ht
    | poly f =>
      have h := in_input ht
      exact hornerJet_mem (hm f) ((h.mul h).mul h) 0 (d f)
  case reg =>
    intro x
    cases x with
    | base b => exact base_smooth_near i D ok b hs
    | poly f =>
      exact .of_forall fun t => hornerJet_smooth (((smooth_input {t}).mul (smooth_input _)).mul
        (smooth_input _)) (p f) 0 (d f)

end Smale7.Fast.Profile.ProfileJets
