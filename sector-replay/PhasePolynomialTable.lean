/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhasePolynomialRange

namespace Smale7.Fast.Profile.PolynomialForm
set_option backward.isDefEq.respectTransparency false
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core Polynomial Finset
open scoped Polynomial BigOperators
open PhysicalCells Enclosure

theorem cos_mem (i : Fin 96) (k : Fin 12) : Real.cos (phase (Gauss.node i) k) ∈ phaseBox i k false := by
  apply mem_archiveBox
  simpa [phase,mul_assoc,Archive.Endpoints.contains] using
    And.intro (Gauss.harmonic_mem i k).1 (Gauss.harmonic_mem i k).2.1

theorem sin_mem (i : Fin 96) (k : Fin 12) : Real.sin (phase (Gauss.node i) k) ∈ phaseBox i k true := by
  apply mem_archiveBox
  simpa [phase,mul_assoc,Archive.Endpoints.contains] using (Gauss.harmonic_mem i k).2.2

private theorem harmonic_mem (k : Fin 12) : latticeModel.harmonic k∈harmonicBox k :=
  mem_archiveBox (lattice_harmonics_enclosed k)

private theorem sign_mem (k : Fin 12) : sg k∈signBox k := by
  simpa [sg,signBox] using IntervalRat.mem_singleton ((-1:ℚ)^(k.val+1))

private theorem nat_mem (n : ℕ) : (n:ℝ)∈IntervalRat.singleton (n:ℚ) := by
  simpa using IntervalRat.mem_singleton (n:ℚ)

theorem db_covers (k : Fin 12) : Covers 12 (db latticeModel k) (harmonicPoly bAmp k) := by
  have h := mono_covers (times_mem (harmonic_mem k) (sign_mem k)) (d:=12) (j:=k.val+1) (by omega)
  simpa only [db,rb,harmonicPoly,bAmp,map_mul,mul_right_comm,mul_assoc,mul_comm,mul_left_comm] using h

theorem dw_covers (i : Fin 96) (k : Fin 12) :
    Covers 12 (dw latticeModel (Gauss.node i) k) (harmonicPoly (wAmp i) k) := by
  have h := mono_covers (times_mem (harmonic_mem k) (mem_badd (cos_mem i k) (mem_bneg (sign_mem k))))
    (d:=12) (j:=k.val+1) (by omega)
  simpa only [dw,rb,harmonicPoly,wAmp,sub_eq_add_neg,map_mul,mul_assoc,mul_comm,mul_left_comm] using h

theorem eh_covers (i : Fin 96) (k : Fin 12) :
    Covers 12 (eh latticeModel (Gauss.node i) k) (harmonicPoly (hAmp i) k) := by
  have h := mono_covers (times_mem (times_mem (nat_mem (harmonicOrder k)) (harmonic_mem k)) (sin_mem i k))
    (d:=12) (j:=k.val+1) (by omega)
  simpa only [eh,rb,harmonicPoly,hAmp,orderBox,map_mul,mul_assoc,mul_comm,mul_left_comm] using h

private theorem radial_covers {p : Fin 12→ℝ[X]} {a : Fin 12→Seq} (h : ∀ k,Covers 12 (p k) (a k)) (j : Fin 13) :
    Covers 12 (pScaled (Fin.cases (-(∑ k,p k)) p) j) (radialVector a j) := by
  simp only [radialVector,tabulate_at,pScaled]
  apply scale_covers (nat_mem _)
  exact Fin.cases (negate_covers (total_covers h)) h j

private theorem angular_covers {p : Fin 12→ℝ[X]} {a : Fin 12→Seq} (h : ∀ k,Covers 12 (p k) (a k)) (j : Fin 13) :
    Covers 12 (Fin.cases (motive:=fun _ => ℝ[X]) (∑ k,p k) (fun k => -p k) j) (angularVector a j) := by
  simp only [angularVector,tabulate_at]
  exact Fin.cases (total_covers h) (fun k => negate_covers (h k)) j

private theorem axis_covers (j : Fin 13) : Covers 0 (pAxis j) (axisBox j) := by
  have h : axis j∈(if j=0 then IntervalRat.singleton 1 else zeroBox) := by
    by_cases h : j=0
    · simp only [axis,if_pos h]; exact_mod_cast IntervalRat.mem_singleton 1
    · simp only [axis,if_neg h]; exact zero_mem
  simpa [pAxis,axisBox] using mono_covers (d:=0) (j:=0) h (by decide)

theorem bilinear_covers {d e : ℕ} {x y : PV} {a b : Fin 13→Seq}
    (hx : ∀ i,Covers d (x i) (a i)) (hy : ∀ j,Covers e (y j) (b j)) :
    Covers (d+e) (pBil x y) (bilinear d e a b) := by
  apply total_covers
  intro i; apply total_covers; intro j
  have hw : ((modeOrder i:ℝ)+modeOrder j)⁻¹∈IntervalRat.singleton (weight i j) := by
    simpa [weight] using IntervalRat.mem_singleton (weight i j)
  rw [mul_comm (x i*y j) (C (((modeOrder i:ℝ)+modeOrder j)⁻¹))]
  exact scale_covers hw (cauchy_covers (hx i) (hy j))

private theorem tangent_covers {p : Fin 12→ℝ[X]} {a : Fin 12→Seq} (h : ∀ k,Covers 12 (p k) (a k)) :
    Covers 12 (∑ k,C (2-(harmonicOrder k:ℝ))*p k) (tangent a) := by
  apply total_covers; intro k
  apply scale_covers _ (h k)
  simpa using IntervalRat.mem_singleton (2-(harmonicOrder k:ℚ))

theorem table_covers (i : Fin 96) (f : Fin 9) :
    Covers (degree f) (field (table latticeModel (Gauss.node i)) f) ((phaseRanges i).get f) := by
  let b := tabulate (harmonicPoly bAmp)
  let w := tabulate (harmonicPoly (wAmp i))
  let h := tabulate (harmonicPoly (hAmp i))
  have hb (k) : Covers 12 (db latticeModel k) (b k) := by simpa [b] using db_covers k
  have hw (k) : Covers 12 (dw latticeModel (Gauss.node i) k) (w k) := by simpa [w] using dw_covers i k
  have hh (k) : Covers 12 (eh latticeModel (Gauss.node i) k) (h k) := by simpa [h] using eh_covers i k
  have br (j) := radial_covers hb j
  have wr (j) := radial_covers hw j
  have hr (j) := angular_covers hh j
  fin_cases f
  · exact bilinear_covers axis_covers br
  · exact bilinear_covers br br
  · exact bilinear_covers axis_covers wr
  · exact bilinear_covers br wr
  · exact bilinear_covers wr wr
  · exact bilinear_covers hr hr
  · exact bilinear_covers hr axis_covers
  · exact tangent_covers hb
  · exact tangent_covers hw

theorem coeff_mem (i : Fin 96) (f : Fin 9) (k : ℕ) :
    (field (table latticeModel (Gauss.node i)) f).coeff k ∈ range i f k := (table_covers i f).mem k

theorem natDegree_le (i : Fin 96) (f : Fin 9) :
    (field (table latticeModel (Gauss.node i)) f).natDegree ≤ degree f := (table_covers i f).degree

theorem horner_eq_eval (i : Fin 96) (f : Fin 9) (z : ℝ) :
    let p := field (table latticeModel (Gauss.node i)) f
    horner p.coeff z 0 (degree f) = p.eval z := horner_eval _ z (natDegree_le i f)

theorem horner_eval_mem (i : Fin 96) (f : Fin 9) {z : ℝ} {Z : IntervalRat} (hz : z∈Z) :
    (field (table latticeModel (Gauss.node i)) f).eval z ∈ hornerBox (range i f) Z 0 (degree f) :=
  eval_mem (table_covers i f) hz

end Smale7.Fast.Profile.PolynomialForm

#print axioms Smale7.Fast.Profile.PolynomialForm.coeff_mem
#print axioms Smale7.Fast.Profile.PolynomialForm.natDegree_le
#print axioms Smale7.Fast.Profile.PolynomialForm.horner_eval_mem
