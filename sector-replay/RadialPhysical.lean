/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialModel

namespace Smale7.Fast.Profile.PhysicalCells
open SphericalLogEnergy SphericalLogEnergy.Sector Term Real Finset
set_option backward.isDefEq.respectTransparency false

def src (a : Source) : Term Base := var (.src a)
def radiusTerm := src .radius
def radialTerm (k : Fin 12) := src (.harmonic k)*pow (pow radiusTerm 3) (k.val+1)
def signTerm (k : Fin 12) : Term Base := rat ((-1:ℚ)^(k.val+1))
def db (k : Fin 12) := radialTerm k*signTerm k
def dw (k : Fin 12) := radialTerm k*(src (.cosine k)-signTerm k)
def eh (k : Fin 12) := rat (harmonicOrder k : ℕ)*radialTerm k*src (.sine k)

def delta0 : Term Base :=
  var .edge-(-(var .logRadius)*rat (1/2)+src .piValue*radiusTerm*rat (1/2))-src .shift-Term.sum 12 db
def deltaW : Term Base := -(Term.sum 12 dw)
def U : Fin 13 → Term Base := fun i => rat (modeOrder i:ℕ)*Fin.cases delta0 db i
def W : Fin 13 → Term Base := fun i => rat (modeOrder i:ℕ)*Fin.cases deltaW dw i
def H : Fin 13 → Term Base := Fin.cases (Term.sum 12 eh) (fun k => -eh k)
def axisTerm (i : Fin 13) : Term Base := if i=0 then 1 else 0
def bilTerm (x y : Fin 13 → Term Base) : Term Base :=
  Term.sum 13 fun i => Term.sum 13 fun j =>
    x i*y j*rat (((modeOrder i:ℚ)+(modeOrder j:ℚ))⁻¹)

def profileCode (k : Fin 6) : Term Base :=
  let s := radiusTerm
  let π' := src .piValue
  let ip := src .piInv
  let ip2 := rat (1/2)*ip
  ![π'*pow s 2*rat (1/8)-s*rat (1/2)+var .logRadius*(rat (1/4)*ip)-
    var .edge*(s-ip)-src .alpha*s*rat (1/2)-src .beta-bilTerm U U*ip2,
    (2*bilTerm U W+bilTerm H H)*ip2,bilTerm W W*ip2,bilTerm H axisTerm*ip,
    2*s*var .slope+1-π'*s-Term.sum 12 (fun k => rat (harmonicOrder k:ℕ)*db k)-2*delta0,
    -(Term.sum 12 fun k => rat (harmonicOrder k:ℕ)*dw k)-2*deltaW] k

private theorem cases_eval (m : Base→ℝ) (x : Term Base) (f : Fin 12 → Term Base) (k : Fin 13) :
    (Fin.cases (motive:=fun _ => Term Base) x f k).scalar reals m=
      Fin.cases (motive:=fun _ => ℝ) (x.scalar reals m) (fun j => (f j).scalar reals m) k := by
  exact Fin.cases rfl (fun _ => rfl) k

private theorem eval_bil (m : Base→ℝ) (x y : Fin 13 → Term Base) :
    (bilTerm x y).scalar reals m=bil (fun i => (x i).scalar reals m) (fun i => (y i).scalar reals m) := by
  simp [bilTerm,bil,div_eq_mul_inv]

theorem profile_correct (i : Fin 96) (s : ℝ) (k : Fin 6) :
    (profileCode k).scalar reals (actual i s)=component (coefficients latticeModel s (Gauss.node i)) k := by
  let m := actual i s
  let u := Gauss.node i
  have rd (j) : (radialTerm j).scalar reals m=r latticeModel s j := by
    simp [m,radialTerm,src,radiusTerm,actual,raw,r,latticeModel,pow_mul]
  have bs (j) : (db j).scalar reals m=dBase latticeModel s j := by
    simp [db,rd,dBase,signTerm,sg]
  have ws (j) : (dw j).scalar reals m=dWidth latticeModel s u j := by
    simp [dw,rd,dWidth,signTerm,sg,src,m,u,actual,raw]
  have es (j) : (eh j).scalar reals m=hSin latticeModel s u j := by
    simp [eh,rd,hSin,src,m,u,actual,raw]
  have b : delta0.scalar reals m=deltaBase latticeModel s := by
    simp [delta0,bs,src,radiusTerm,deltaBase,m,actual,raw,latticeModel,div_eq_mul_inv]
  have w : deltaW.scalar reals m=deltaWidth latticeModel s u := by simp [deltaW,ws,deltaWidth]
  have us : (fun j => (U j).scalar reals m)=scaled (radialBase latticeModel s) := by
    funext j; simp [U,cases_eval,b,bs,scaled,radialBase]
  have vs : (fun j => (W j).scalar reals m)=scaled (radialWidth latticeModel s u) := by
    funext j; simp [W,cases_eval,w,ws,scaled,radialWidth]
  have hs : (fun j => (H j).scalar reals m)=angularSin latticeModel s u := by
    funext j; simp [H,cases_eval,es,angularSin]
  have ax : (fun j => (axisTerm j).scalar reals m)=axis := by
    funext j; by_cases h : j=0 <;> simp [h,axisTerm,axis]
  change (profileCode k).scalar reals m=component (coefficients latticeModel s u) k
  fin_cases k <;> simp [profileCode,component,coefficients,eval_bil,us,vs,hs,ax,src,radiusTerm,
    tanBase,tanWidth,bs,ws,b,w,m,u,actual,raw,latticeModel,div_eq_mul_inv] <;> ring_nf <;> simp

theorem profile_polynomial (k : Fin 6) : (profileCode k).polynomial=true := by
  have pp (j) : (radialTerm j).polynomial=true := Bool.and_eq_true_iff.mpr
    ⟨rfl,polynomial_pow _ (polynomial_pow _ rfl 3) _⟩
  have pb (j) : (db j).polynomial=true := Bool.and_eq_true_iff.mpr ⟨pp j,rfl⟩
  have pw (j) : (dw j).polynomial=true := Bool.and_eq_true_iff.mpr ⟨pp j,rfl⟩
  have pe (j) : (eh j).polynomial=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,pp j⟩,rfl⟩
  have b : delta0.polynomial=true := Bool.and_eq_true_iff.mpr ⟨rfl,polynomial_sum _ _ pb⟩
  have w : deltaW.polynomial=true := polynomial_sum _ _ pw
  have us (j) : (U j).polynomial=true := Bool.and_eq_true_iff.mpr ⟨rfl,Fin.cases b pb j⟩
  have vs (j) : (W j).polynomial=true := Bool.and_eq_true_iff.mpr ⟨rfl,Fin.cases w pw j⟩
  have hs (j) : (H j).polynomial=true := Fin.cases (polynomial_sum _ _ pe) pe j
  have ax (j) : (axisTerm j).polynomial=true := by by_cases h : j=0 <;> simp [axisTerm,h] <;> rfl
  have bi (x y : Fin 13 → Term Base) (hx : ∀ j,(x j).polynomial=true) (hy : ∀ j,(y j).polynomial=true) :
      (bilTerm x y).polynomial=true := polynomial_sum _ _ fun i => polynomial_sum _ _ fun j =>
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hx i,hy j⟩,rfl⟩
  have sb := polynomial_sum 12 (fun k => rat (harmonicOrder k:ℕ)*db k)
    (fun k => by change (true && (db k).polynomial)=true; simp [pb])
  have sw := polynomial_sum 12 (fun k => rat (harmonicOrder k:ℕ)*dw k)
    (fun k => by change (true && (dw k).polynomial)=true; simp [pw])
  fin_cases k <;> simp only [profileCode,Matrix.cons_val_zero,Matrix.cons_val_succ]
    <;> repeat' first | exact b | exact w | exact sb | exact sw | exact bi _ _ us us | exact bi _ _ us vs |
      exact bi _ _ vs vs | exact bi _ _ hs hs | exact bi _ _ hs ax | rfl |
      apply Bool.and_eq_true_iff.mpr; constructor

end Smale7.Fast.Profile.PhysicalCells
