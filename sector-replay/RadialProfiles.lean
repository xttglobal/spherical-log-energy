/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteSector

noncomputable section
namespace Smale7.Fast.Profile
open SphericalLogEnergy.Sector Real Finset
open scoped BigOperators

abbrev V := Fin 13 → ℝ

def bil (x y : V) : ℝ := ∑ i, ∑ j,
  x i * y j / ((modeOrder i : ℝ) + modeOrder j)

theorem bil_symm (x y : V) : bil x y = bil y x := by
  unfold bil
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm, add_comm]

theorem addL (x y z : V) : bil (x+y) z = bil x z + bil y z := by
  simp [bil, Pi.add_apply,add_mul,add_div,Finset.sum_add_distrib]

theorem smulL (a : ℝ) (x y : V) : bil (a • x) y = a * bil x y := by
  simp [bil, Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_div_assoc,mul_assoc]

theorem addR (x y z : V) : bil x (y+z) = bil x y + bil x z := by
  rw [bil_symm,addL,bil_symm y x,bil_symm z x]

theorem smulR (a : ℝ) (x y : V) : bil x (a • y) = a * bil x y := by
  rw [bil_symm,smulL,bil_symm y x]

def axis : V := fun i => if i=0 then 1 else 0

theorem axis_norm : bil axis axis=1/4 := by
  norm_num [bil,axis,modeOrder,ite_mul,mul_ite,ite_div]

private theorem expandQ (x y : V) (a b : ℝ) :
    bil (a • x+b • y) (a • x+b • y) =
      a^2*bil x x+2*a*b*bil x y+b^2*bil y y := by
  rw [addL,smulL,smulL,addR,addR,smulR,smulR,smulR,smulR,bil_symm y x]
  ring

def scaled (x : V) : V := fun i => (modeOrder i:ℝ)*x i

private theorem energy (M : Modes) :
    M.dirichlet = bil (scaled M.radial) (scaled M.radial) + bil M.angular M.angular := by
  simp [Modes.dirichlet,bil,scaled,add_div,Finset.sum_add_distrib]

def r (P : FiniteModel) (s : ℝ) (k : Fin 12) := P.harmonic k * s^(3*(k.val+1))
def sg (k : Fin 12) : ℝ := (-1:ℝ)^(k.val+1)
def phase (u : ℝ) (k : Fin 12) : ℝ := ((k.val+1:ℕ):ℝ)*π*u
def dBase (P : FiniteModel) (s : ℝ) (k : Fin 12) := r P s k * sg k
def dWidth (P : FiniteModel) (s u : ℝ) (k : Fin 12) := r P s k*(cos (phase u k)-sg k)
def hSin (P : FiniteModel) (s u : ℝ) (k : Fin 12) := (harmonicOrder k:ℝ)*r P s k*sin (phase u k)

def deltaBase (P : FiniteModel) (s : ℝ) :=
  P.edgeTrace s - (-log s/2+π*s/2)-P.shift-∑ k,dBase P s k
def deltaWidth (P : FiniteModel) (s u : ℝ) := -∑ k,dWidth P s u k
def radialBase (P : FiniteModel) (s : ℝ) : V := Fin.cases (deltaBase P s) (dBase P s)
def radialWidth (P : FiniteModel) (s u : ℝ) : V := Fin.cases (deltaWidth P s u) (dWidth P s u)
def angularSin (P : FiniteModel) (s u : ℝ) : V :=
  Fin.cases (∑ k,hSin P s u k) (fun k => -hSin P s u k)
def tanBase (P : FiniteModel) (s : ℝ) :=
  2*s*P.edgeTraceSlope s+1-π*s-(∑ k,(harmonicOrder k:ℝ)*dBase P s k)-2*deltaBase P s
def tanWidth (P : FiniteModel) (s u : ℝ) :=
  -(∑ k,(harmonicOrder k:ℝ)*dWidth P s u k)-2*deltaWidth P s u

private theorem components (P : FiniteModel) (d m w u : ℝ) :
    let θ := m+w*u
    let s := (d/cos θ)^2
    let a := 6*w/π
    (P.modes d m w u).radial = radialBase P s+a^2 • radialWidth P s u ∧
    (P.modes d m w u).angular = a • angularSin P s u +
      (tan θ*(tanBase P s+a^2*tanWidth P s u)) • axis := by
  dsimp only
  let s := (d/cos (m+w*u))^2
  let a := 6*w/π
  let D (k : Fin 12) := r P s k*(sg k + a^2*(cos (phase u k)-sg k))
  have hd (k : Fin 12) : D k=dBase P s k+a^2*dWidth P s u k := by
    dsimp [D,dBase,dWidth]; ring
  have hs : ∑ k,D k=(∑ k,dBase P s k)+a^2*(∑ k,dWidth P s u k) := by
    simp only [hd,Finset.sum_add_distrib,Finset.mul_sum]
  have hn : ∑ k,(harmonicOrder k:ℝ)*D k =
      (∑ k,(harmonicOrder k:ℝ)*dBase P s k)+a^2*(∑ k,(harmonicOrder k:ℝ)*dWidth P s u k) := by
    simp only [hd,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hz : P.edgeTrace s-(-log s/2+π*s/2)-P.shift-(∑ k,D k)=deltaBase P s+a^2*deltaWidth P s u := by
    rw [hs]; dsimp [deltaBase,deltaWidth]; ring
  constructor
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact hz
    · exact hd k
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change (2*s*P.edgeTraceSlope s+1-π*s-(∑ k,(harmonicOrder k:ℝ)*D k)-
          2*(P.edgeTrace s-(-log s/2+π*s/2)-P.shift-(∑ k,D k)))*tan (m+w*u)+
          a*(∑ k,hSin P s u k) = a*(∑ k,hSin P s u k)+
          tan (m+w*u)*(tanBase P s+a^2*tanWidth P s u)*1
      rw [hn,hz]; dsimp [tanBase,tanWidth]; ring
    · change -a*(harmonicOrder k:ℝ)*r P s k*sin (phase u k) =
          a*(-hSin P s u k)+tan (m+w*u)*(tanBase P s+a^2*tanWidth P s u)*(if k.succ=0 then 1 else 0)
      rw [if_neg (Fin.succ_ne_zero k)]
      dsimp [hSin]; ring

/-- Six radial coefficients determine the complete integrand at a quadrature
node. The zeroth coefficient and the first tangent factor are independent
of the node phase. -/
structure Coefficients where
  base : ℝ
  width2 : ℝ
  width4 : ℝ
  cross : ℝ
  tangent : ℝ
  tangent2 : ℝ

def coefficients (P : FiniteModel) (s u : ℝ) : Coefficients :=
  let U := scaled (radialBase P s)
  let V' := scaled (radialWidth P s u)
  let H := angularSin P s u
  ⟨π*s^2/8-s/2+log s/(4*π)-P.edgeTrace s*(s-π⁻¹)-P.alpha*s/2-P.beta-bil U U/(2*π),
    (2*bil U V'+bil H H)/(2*π), bil V' V'/(2*π),bil H axis/π,tanBase P s,tanWidth P s u⟩

def evaluate (p : Coefficients) (a t : ℝ) : ℝ :=
  let h := t*(p.tangent+a^2*p.tangent2)
  p.base-a^2*p.width2-a^4*p.width4-a*h*p.cross-h^2/(8*π)

theorem integrand_eq (P : FiniteModel) (d m w u : ℝ) :
    P.integrand d m w u = evaluate (coefficients P ((d/cos (m+w*u))^2) u)
      (6*w/π) (tan (m+w*u)) := by
  let s := (d/cos (m+w*u))^2
  let a := 6*w/π
  let t := tan (m+w*u)
  have ⟨hr,ha⟩ := components P d m w u
  have hscale : scaled (radialBase P s + a^2 • radialWidth P s u) =
      (1:ℝ) • scaled (radialBase P s) + a^2 • scaled (radialWidth P s u) := by
    funext i; simp [scaled,mul_add]; ring
  change π*s^2/8-s/2+log s/(4*π)-P.edgeTrace s*(s-π⁻¹)-
    (P.modes d m w u).dirichlet/(2*π)-P.alpha*s/2-P.beta = evaluate (coefficients P s u) a t
  rw [energy,hr,ha,hscale,expandQ,expandQ,axis_norm]
  simp only [evaluate,coefficients,t,a,s,div_eq_mul_inv,mul_inv_rev]
  ring

end Smale7.Fast.Profile
#print axioms Smale7.Fast.Profile.integrand_eq
