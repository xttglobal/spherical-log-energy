/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialProfiles

noncomputable section
namespace Smale7.Fast.Profile.PolynomialForm
open SphericalLogEnergy SphericalLogEnergy.Sector Real Polynomial Finset
open scoped BigOperators Polynomial

abbrev PV := Fin 13 → ℝ[X]
def atZ (v : PV) (z : ℝ) : V := fun i => (v i).eval z
def pAxis : PV := fun i => C (axis i)
def pScaled (v : PV) : PV := fun i => C (modeOrder i:ℝ)*v i

def pBil (x y : PV) : ℝ[X] :=
  ∑ i, ∑ j, x i*y j*C (((modeOrder i:ℝ)+modeOrder j)⁻¹)

theorem eval_bil (x y : PV) (z : ℝ) :
    (pBil x y).eval z = bil (atZ x z) (atZ y z) := by
  simp [pBil,bil,atZ,eval_finsetSum,div_eq_mul_inv]

def rb (P : FiniteModel) (k : Fin 12) : ℝ[X] := C (P.harmonic k)*X^(k.val+1)
def db (P : FiniteModel) (k : Fin 12) := rb P k*C (sg k)
def dw (P : FiniteModel) (u : ℝ) (k : Fin 12) := rb P k*C (cos (phase u k)-sg k)
def eh (P : FiniteModel) (u : ℝ) (k : Fin 12) := C (harmonicOrder k:ℝ)*rb P k*C (sin (phase u k))

private theorem eval_db (P : FiniteModel) (s : ℝ) (k : Fin 12) : (db P k).eval (s^3)=dBase P s k := by
  simp [db,rb,dBase,r,pow_mul] <;> ring
private theorem eval_dw (P : FiniteModel) (s u : ℝ) (k : Fin 12) : (dw P u k).eval (s^3)=dWidth P s u k := by
  simp [dw,rb,dWidth,r,pow_mul]
private theorem eval_eh (P : FiniteModel) (s u : ℝ) (k : Fin 12) : (eh P u k).eval (s^3)=hSin P s u k := by
  simp [eh,rb,hSin,r,pow_mul]

def bvec (P : FiniteModel) : PV := pScaled (Fin.cases (-(∑ k,db P k)) (db P))
def wvec (P : FiniteModel) (u : ℝ) : PV := pScaled (Fin.cases (-(∑ k,dw P u k)) (dw P u))
def hvec (P : FiniteModel) (u : ℝ) : PV := Fin.cases (∑ k,eh P u k) (fun k => -eh P u k)
def mainRadial (P : FiniteModel) (s : ℝ) := P.edgeTrace s-(-log s/2+π*s/2)-P.shift

private theorem base_vec (P : FiniteModel) (s : ℝ) :
    scaled (radialBase P s) = (2*mainRadial P s) • axis + atZ (bvec P) (s^3) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [scaled,radialBase,deltaBase,mainRadial,axis,bvec,pScaled,atZ,modeOrder,eval_finsetSum,eval_db]
    <;> ring
  · simp [scaled,radialBase,axis,bvec,pScaled,atZ,eval_db,Fin.succ_ne_zero]

private theorem width_vec (P : FiniteModel) (s u : ℝ) :
    scaled (radialWidth P s u) = atZ (wvec P u) (s^3) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [scaled,radialWidth,deltaWidth,wvec,pScaled,atZ,eval_finsetSum,eval_dw]
  · simp [scaled,radialWidth,wvec,pScaled,atZ,eval_dw]

private theorem angular_vec (P : FiniteModel) (s u : ℝ) :
    angularSin P s u = atZ (hvec P u) (s^3) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [angularSin,hvec,atZ,eval_finsetSum,eval_eh]
  · simp [angularSin,hvec,atZ,eval_eh]

/-- The coefficients are fixed for each Gauss phase and can be convolved once.
Evaluation of these polynomials at s³ shares the table between all physical boxes. -/
structure Polys where
  eb : ℝ[X]
  bb : ℝ[X]
  ew : ℝ[X]
  bw : ℝ[X]
  ww : ℝ[X]
  hh : ℝ[X]
  he : ℝ[X]
  tb : ℝ[X]
  tw : ℝ[X]

def table (P : FiniteModel) (u : ℝ) : Polys :=
  let b := bvec P
  let w := wvec P u
  let h := hvec P u
  ⟨pBil pAxis b,pBil b b,pBil pAxis w,pBil b w,pBil w w,pBil h h,pBil h pAxis,
    ∑ k, C (2-(harmonicOrder k:ℝ))*db P k,∑ k, C (2-(harmonicOrder k:ℝ))*dw P u k⟩

def fromTable (P : FiniteModel) (s : ℝ) (p : Polys) : Coefficients :=
  let x := mainRadial P s
  let z := s^3
  let base := π*s^2/8-s/2+log s/(4*π)-P.edgeTrace s*(s-π⁻¹)-P.alpha*s/2-P.beta
  ⟨base-(x^2+4*x*p.eb.eval z+p.bb.eval z)/(2*π),
   (4*x*p.ew.eval z+2*p.bw.eval z+p.hh.eval z)/(2*π),
   p.ww.eval z/(2*π),p.he.eval z/π,
   2*s*P.edgeTraceSlope s+1-π*s-2*x+p.tb.eval z,p.tw.eval z⟩

private theorem axis_at (z : ℝ) : atZ pAxis z=axis := by funext i; simp [atZ,pAxis]

theorem recover (P : FiniteModel) (s u : ℝ) : coefficients P s u = fromTable P s (table P u) := by
  let x := mainRadial P s
  let b := atZ (bvec P) (s^3)
  let w := atZ (wvec P u) (s^3)
  have rb0 : bil (scaled (radialBase P s)) (scaled (radialBase P s)) =
      x^2+4*x*bil axis b+bil b b := by
    rw [base_vec,addL,smulL,addR,addR,smulR,smulR,axis_norm,bil_symm _ axis]
    dsimp [x,b]; ring
  have rbw : bil (scaled (radialBase P s)) (scaled (radialWidth P s u)) =
      2*x*bil axis w+bil b w := by
    rw [base_vec,width_vec,addL,smulL]
  have sums (f : Fin 12 → ℝ) :
      (∑ k,(2-(harmonicOrder k:ℝ))*f k) =
        2*(∑ k,f k)-(∑ k,(harmonicOrder k:ℝ)*f k) := by
    simp [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  dsimp only [coefficients]
  rw [rb0,rbw]
  simp only [fromTable,table,width_vec,angular_vec,eval_bil,axis_at,
    eval_finsetSum,eval_mul,eval_C,eval_db,eval_dw,sums,tanBase,tanWidth,deltaBase,deltaWidth,
    x,b,w,mainRadial]
  congr 1 <;> ring

theorem integrand_fromTable (P : FiniteModel) (d m w u : ℝ) :
    P.integrand d m w u = evaluate (fromTable P ((d/cos (m+w*u))^2) (table P u))
      (6*w/π) (tan (m+w*u)) := by rw [integrand_eq,recover]

/-- All physical boxes use the same 96 polynomial tables. -/
theorem finiteAction_fromTable (P : FiniteModel) (d m w : ℝ) :
    P.finiteAction d m w = w * (∑ i : Fin 96,
      let u := Gauss.node i
      let θ := m+w*u
      Gauss.weight i * evaluate (fromTable P ((d/cos θ)^2) (table P u))
        (6*w/π) (tan θ)) - P.gamma := by
  simp only [FiniteModel.finiteAction,integrand_fromTable]

end Smale7.Fast.Profile.PolynomialForm
#print axioms Smale7.Fast.Profile.PolynomialForm.finiteAction_fromTable
