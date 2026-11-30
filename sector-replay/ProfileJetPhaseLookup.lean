/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhasePolynomialTable

namespace Smale7.Fast.Profile.ProfileJets.PhaseLookup
open LeanCert.Core PhysicalCells PolynomialForm PolynomialForm.Enclosure

abbrev View := ℕ → IntervalRat

def clip (d : ℕ) (f : View) (k : ℕ) : IntervalRat :=
  if k ≤ d then f k else zeroBox

private theorem pack_eq_clip (d : ℕ) (f : View) (k : ℕ) : (pack d f) k = clip d f k := by
  by_cases h : k ≤ d
  · rw [pack_at f h,clip,if_pos h]
  · rw [pack_after f (Nat.lt_of_not_ge h),clip,if_neg h]

def monoView (d j : ℕ) (b : IntervalRat) : View :=
  clip d fun k => if k = j then b else zeroBox

def negateView (d : ℕ) (a : View) : View := clip d fun k => boxes.neg (a k)
def scaleView (d : ℕ) (v : IntervalRat) (a : View) : View := clip d fun k => times v (a k)
def totalView (n d : ℕ) (a : Fin n → View) : View :=
  clip d fun k => sumBox n fun j => a j k

def cauchyView (d e : ℕ) (a b : View) : View :=
  clip (d+e) fun k => sumBox (k+1) fun j => times (a j.val) (b (k-j.val))

private theorem mono_eq (d j) (b : IntervalRat) (k) :
    (mono d j b) k = monoView d j b k := pack_eq_clip _ _ _

private theorem negate_eq (d) (b : Seq) (a : View) (h : ∀ k, b k = a k) (k) :
    (negate d b) k = negateView d a k := by simp only [negate,pack_eq_clip,negateView,h]

private theorem scale_eq (d) (v : IntervalRat) (b : Seq) (a : View)
    (h : ∀ k, b k = a k) (k) : (scale d v b) k = scaleView d v a k := by
  simp only [scale,pack_eq_clip,scaleView,h]

private theorem total_eq (n d) (b : Fin n → Seq) (a : Fin n → View)
    (h : ∀ j k, (b j) k = a j k) (k) : (total n d b) k = totalView n d a k := by
  simp only [total,pack_eq_clip,totalView,tabulate_at,h]

private theorem cauchy_eq (d e) (b₁ b₂ : Seq) (a₁ a₂ : View)
    (h₁ : ∀ k, b₁ k = a₁ k) (h₂ : ∀ k, b₂ k = a₂ k) (k) :
    (cauchy d e b₁ b₂) k = cauchyView d e a₁ a₂ k := by
  simp only [cauchy,pack_eq_clip,cauchyView,h₁,h₂]

def harmonicView (amp : Fin 12 → IntervalRat) (j : Fin 12) : View :=
  monoView 12 (j.val+1) (amp j)

def radialView (a : Fin 12 → View) (j : Fin 13) : View :=
  scaleView 12 (IntervalRat.singleton (SphericalLogEnergy.Sector.modeOrder j : ℚ))
    (Fin.cases (negateView 12 (totalView 12 12 a)) a j)

def angularView (a : Fin 12 → View) : Fin 13 → View :=
  Fin.cases (totalView 12 12 a) (fun j => negateView 12 (a j))

def axisView (j : Fin 13) : View :=
  monoView 0 0 (if j = 0 then IntervalRat.singleton 1 else zeroBox)

def bilinearView (d e : ℕ) (a b : Fin 13 → View) : View :=
  totalView 13 (d+e) fun i => totalView 13 (d+e) fun j =>
    scaleView (d+e) (IntervalRat.singleton (weight i j)) (cauchyView d e (a i) (b j))

def tangentView (a : Fin 12 → View) : View :=
  totalView 12 12 fun k =>
    scaleView 12 (IntervalRat.singleton (2-(SphericalLogEnergy.Sector.harmonicOrder k:ℚ))) (a k)

private theorem harmonic_eq (a : Fin 12 → IntervalRat) (j k) :
    (harmonicPoly a j) k = harmonicView a j k := mono_eq _ _ _ _

private theorem axis_eq (j k) : (axisBox j) k = axisView j k := mono_eq _ _ _ _

private theorem radial_eq (b : Fin 12 → Seq) (a : Fin 12 → View)
    (h : ∀ j k, (b j) k = a j k) (j k) : (radialVector b j) k = radialView a j k := by
  simp only [radialVector,radialView,tabulate_at]
  apply scale_eq
  refine Fin.cases ?_ (fun j => h j) j
  exact negate_eq 12 _ _ (total_eq 12 12 _ _ h)

private theorem angular_eq (b : Fin 12 → Seq) (a : Fin 12 → View)
    (h : ∀ j k, (b j) k = a j k) (j k) : (angularVector b j) k = angularView a j k := by
  simp only [angularVector,angularView,tabulate_at]
  exact Fin.cases (total_eq 12 12 _ _ h) (fun j => negate_eq 12 _ _ (h j)) j k

private theorem bilinear_eq (d e) (b₁ b₂ : Fin 13 → Seq) (a₁ a₂ : Fin 13 → View)
    (h₁ : ∀ j k, (b₁ j) k = a₁ j k) (h₂ : ∀ j k, (b₂ j) k = a₂ j k) (k) :
    (bilinear d e b₁ b₂) k = bilinearView d e a₁ a₂ k := by
  apply total_eq
  intro i
  apply total_eq
  intro j
  exact scale_eq _ _ _ _ (cauchy_eq d e _ _ _ _ (h₁ i) (h₂ j))

private theorem tangent_eq (b : Fin 12 → Seq) (a : Fin 12 → View)
    (h : ∀ j k, (b j) k = a j k) (k) : (tangent b) k = tangentView a k := by
  apply total_eq
  intro i
  exact scale_eq _ _ _ _ (h i)

/-- Evaluate one coefficient without materializing unrelated degrees in the kernel.
This is the same interval calculation as the compiled phase range table. -/
def read (i : Fin 96) (f : Fin 9) : View :=
  let db := harmonicView bAmp
  let dw := harmonicView (wAmp i)
  let b := radialView db
  let w := radialView dw
  let h := angularView (harmonicView (hAmp i))
  ![bilinearView 0 12 axisView b,bilinearView 12 12 b b,bilinearView 0 12 axisView w,
    bilinearView 12 12 b w,bilinearView 12 12 w w,bilinearView 12 12 h h,
    bilinearView 12 0 h axisView,tangentView db,tangentView dw] f

theorem read_eq_range (i : Fin 96) (f : Fin 9) (k : ℕ) : read i f k = range i f k := by
  have hb := radial_eq (tabulate (harmonicPoly bAmp)) (harmonicView bAmp)
    (fun j k => by simpa only [tabulate_at] using harmonic_eq bAmp j k)
  have hw := radial_eq (tabulate (harmonicPoly (wAmp i))) (harmonicView (wAmp i))
    (fun j k => by simpa only [tabulate_at] using harmonic_eq (wAmp i) j k)
  have hh := angular_eq (tabulate (harmonicPoly (hAmp i))) (harmonicView (hAmp i))
    (fun j k => by simpa only [tabulate_at] using harmonic_eq (hAmp i) j k)
  symm
  fin_cases f
  · exact bilinear_eq 0 12 _ _ _ _ axis_eq hb k
  · exact bilinear_eq 12 12 _ _ _ _ hb hb k
  · exact bilinear_eq 0 12 _ _ _ _ axis_eq hw k
  · exact bilinear_eq 12 12 _ _ _ _ hb hw k
  · exact bilinear_eq 12 12 _ _ _ _ hw hw k
  · exact bilinear_eq 12 12 _ _ _ _ hh hh k
  · exact bilinear_eq 12 0 _ _ _ _ hh axis_eq k
  · exact tangent_eq _ _ (fun j k => by simpa only [tabulate_at] using harmonic_eq bAmp j k) k
  · exact tangent_eq _ _ (fun j k => by simpa only [tabulate_at] using harmonic_eq (wAmp i) j k) k

end Smale7.Fast.Profile.ProfileJets.PhaseLookup
