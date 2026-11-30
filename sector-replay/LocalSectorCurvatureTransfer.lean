/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LocalSectorCurvatureRay
import LocalReferenceTransfer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
namespace SectorJet
open Smale7 Smale7.C07 SphericalLogEnergy.Sector SphericalLogEnergy.Triangular Set Real Filter Topology

/-- Scalar curvature control for the physical error on affine parameter lines. -/
def LocalDirectionalError : Prop := ∀ {d m w : ℝ},localBox.Contains d m w → ∀ x y z : ℝ,
  let g := fun t : ℝ => exactMargin (d+t*x) (m+t*y) (w+t*z)-
    latticeModel.finiteAction (d+t*x) (m+t*y) (w+t*z)
  ContDiffAt ℝ 2 g 0 ∧ |deriv (deriv g) 0|≤(38/10^8)*(max |x| (max |y| |z|))^2

private theorem error_shift {F : ℝ → ℝ} (t : ℝ) (b : ℝ)
    (h : ContDiffAt ℝ 2 (fun s => F (t+s)) 0 ∧ |deriv (deriv (fun s => F (t+s))) 0| ≤ b) :
    ContDiffAt ℝ 2 F t ∧ |deriv (deriv F) t| ≤ b := by
  have h₀ : ContDiffAt ℝ 2 (fun s => F (t+s)) (t-t) := by simpa using h.1
  have cs := h₀.comp t (f:=fun r : ℝ => r-t) (contDiffAt_id.sub contDiffAt_const)
  constructor
  · have shift (r : ℝ) : t+(r-t)=r := by ring
    simpa only [Function.comp_def,shift] using cs
  · have eq : deriv (fun s => F (t+s))=(fun s => deriv F (t+s)) := funext (deriv_comp_const_add F t)
    simpa only [eq,deriv_comp_const_add,add_zero] using h.2

private theorem corrected_matrix (A : Smale7.Symmetric3 ℝ) (x y z e : ℝ)
    (he : |e| ≤ (38/10^8)*(max |x| (max |y| |z|))^2) :
    ∃ H : SphericalLogEnergy.Sector.Symmetric3 ℝ,
      |H.xx-A.xx| ≤ 0.0000005 ∧ |H.yy-A.yy| ≤ 0.0000005 ∧ |H.zz-A.zz| ≤ 0.0000005 ∧
      |H.xy-A.xy| ≤ 0.0000005 ∧ |H.xz-A.xz| ≤ 0.0000005 ∧ |H.yz-A.yz| ≤ 0.0000005 ∧
      (sectorMatrix A).eval x y z+e=H.eval x y z := by
  let S := x^2+y^2+z^2
  have bound : (max |x| (max |y| |z|))^2 ≤ S := by
    rcases le_total |y| |z| with h|h <;> simp only [max_eq_right h,max_eq_left h] <;>
      first
      | rcases le_total |x| |z| with k|k <;> simp only [max_eq_right k,max_eq_left k,sq_abs] <;>
          dsimp only [S] <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
      | rcases le_total |x| |y| with k|k <;> simp only [max_eq_right k,max_eq_left k,sq_abs] <;>
          dsimp only [S] <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
  have hS : 0≤S := by dsimp [S]; positivity
  have error : |e|≤(0.0000005:ℝ)*S :=
    he.trans ((mul_le_mul_of_nonneg_left bound (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) hS))
  let δ := e/S
  have hδ : |δ|≤0.0000005 := by
    by_cases hn : S=0
    · norm_num [δ,hn]
    · change |e/S|≤0.0000005
      rw [abs_div,abs_of_nonneg hS,div_le_iff₀ (lt_of_le_of_ne hS (Ne.symm hn))]; exact error
  have es : δ*S=e := by
    by_cases hn : S=0
    · have ez : e=0 := abs_nonpos_iff.mp (by simpa [hn] using error)
      simp [hn,ez]
    · exact div_mul_cancel₀ _ hn
  refine ⟨⟨A.xx+δ,A.yy+δ,A.zz+δ,A.xy,A.xz,A.yz⟩,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | simpa using hδ | norm_num
  dsimp only [S] at es
  dsimp [SphericalLogEnergy.Sector.Symmetric3.eval,sectorMatrix]
  linarith only [es]

private theorem reference_affine (x y z t : ℝ) :
    rayPoint x y z t=(![inradius,0,π/6] : Parameters3)+t • (![x,y,z] : Parameters3) := by
  ext i; fin_cases i <;> simp [rayPoint,Pi.smul_apply,smul_eq_mul]

private theorem along_ray {x y z t : ℝ} (er : LocalDirectionalError)
    (hb : localBox.Contains ((rayPoint x y z t) 0) ((rayPoint x y z t) 1) ((rayPoint x y z t) 2)) :
    let F := fun r => finiteValue (rayPoint x y z r)
    let E := fun r => rayMargin x y z r-F r
    ContDiffAt ℝ 2 F t ∧ ContDiffAt ℝ 2 E t ∧ |deriv (deriv E) t|≤(38/10^8)*(max |x| (max |y| |z|))^2 ∧
    deriv (deriv F) t=(sectorMatrix (finiteHessian (rayPoint x y z t))).eval x y z := by
  let F := fun r => finiteValue (rayPoint x y z r)
  let E := fun r => rayMargin x y z r-F r
  have Eshift (s : ℝ) : E (t+s)=
      exactMargin ((rayPoint x y z t) 0+s*x) ((rayPoint x y z t) 1+s*y) ((rayPoint x y z t) 2+s*z)-
      latticeModel.finiteAction ((rayPoint x y z t) 0+s*x) ((rayPoint x y z t) 1+s*y) ((rayPoint x y z t) 2+s*z) := by
    dsimp [E,F,rayMargin,rayPoint,finiteValue]; ring_nf
  have e := er hb x y z
  have cs := error_shift (F:=E) t ((38/10^8)*(max |x| (max |y| |z|))^2) (by simpa only [Eshift] using e)
  have base : ContDiffAt ℝ 2 finiteValue (rayPoint x y z t) := local_finiteAction_contDiff hb
  have line : ContDiffAt ℝ 2 (rayPoint x y z) t := by
    simp only [funext (reference_affine x y z)]; fun_prop
  refine ⟨base.comp t (f:=rayPoint x y z) line,cs.1,cs.2,?_⟩
  have b := hb; rw [reference_affine] at b
  have fin := finite_directional_second (![inradius,0,π/6]) (![x,y,z]) t b
  simpa only [reference_affine, show (![x,y,z] : Parameters3) 0 = x from rfl,
    show (![x,y,z] : Parameters3) 1 = y from rfl, show (![x,y,z] : Parameters3) 2 = z from rfl] using fin

/-- The scalar curvature error is distributed equally across the three diagonal
coefficients. The certified segment theorem supplies the local quadratic bound. -/
theorem local_quadratic_of_directional_error
    (hf : ∀ p : Parameters3,localBox.Contains (p 0) (p 1) (p 2) → LocalFiniteBounds (finiteHessian p))
    (he : LocalDirectionalError) {d m w : ℝ} (hb : localBox.Contains d m w) :
    0.0018*((d-inradius)^2+m^2+(w-π/6)^2) ≤ exactMargin d m w := by
  let x := d-inradius
  let z := w-π/6
  let F := fun r => finiteValue (rayPoint x m z r)
  let E := fun r => rayMargin x m z r-F r
  have box (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := along_ray he (ray_mem hb ht)
  have total : rayMargin x m z=F+E := by funext r; dsimp [F,E]; ring
  apply exact_local_quadratic hb hf
  · intro t ht
    have b := box t ht
    change ContDiffAt ℝ 2 (rayMargin x m z) t
    rw [total]; exact b.1.add b.2.1
  · intro t ht
    have b := box t ⟨ht.1.le,ht.2.le⟩
    have em := corrected_matrix (finiteHessian (rayPoint x m z t)) x m z (deriv (deriv E) t) b.2.2.1
    obtain ⟨H,xx,yy,zz,xy,xz,yz,eq⟩ := em
    refine ⟨H,xx,yy,zz,xy,xz,yz,?_⟩
    have add := iteratedDeriv_add (n:=2) (f:=F) (g:=E) b.1 b.2.1
    change deriv (deriv (rayMargin x m z)) t=_
    rw [total]
    have second (g : ℝ → ℝ) : iteratedDeriv 2 g=deriv (deriv g) := by
      calc
        iteratedDeriv 2 g=deriv (iteratedDeriv 1 g) := iteratedDeriv_succ
        _=deriv (deriv g) := by rw [iteratedDeriv_one]
    simp only [second] at add
    have actual : deriv (deriv F) t=(sectorMatrix (finiteHessian (rayPoint x m z t))).eval x m z := b.2.2.2
    rw [add,actual]; exact eq

end SectorJet
