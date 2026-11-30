/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialParamGeometry
import RadialCell

noncomputable section
namespace Smale7.Fast.Profile.Param
open LeanCert.Core SphericalLogEnergy SphericalLogEnergy.Sector Real Filter
open scoped BigOperators Topology Jet
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

/-- Value and the two ordinary derivatives of one univariate coefficient. -/
structure CoefficientJet (α : Type) where
  value : α
  first : α
  second : α

def radialCoefficient (P : FiniteModel) (u : ℝ) (k : Fin 6) (s : ℝ) : ℝ :=
  component (coefficients P s u) k

def radialData (P : FiniteModel) (u s : ℝ) (k : Fin 6) : CoefficientJet ℝ :=
  let f := radialCoefficient P u k
  ⟨f s, deriv f s, deriv (deriv f) s⟩

def CoefficientJet.Contains (I : CoefficientJet IntervalRat) (x : CoefficientJet ℝ) : Prop :=
  x.value ∈ I.value ∧ x.first ∈ I.first ∧ x.second ∈ I.second

def RadialRegularAt (P : FiniteModel) (u s : ℝ) : Prop :=
  ∀ k, DifferentiableAt ℝ (radialCoefficient P u k) s ∧
    DifferentiableAt ℝ (deriv (radialCoefficient P u k)) s

private def liftCoefficient [Add α] [Mul α] (s : Jet α) (c : CoefficientJet α) : Jet α :=
  s.lift c.value c.first c.second

/-- The six-coefficient profile expression with both angular contributions. -/
def evaluateJet [Add α] [Sub α] [Mul α] (zero norm : α) (amp t s : Jet α)
    (data : Fin 6 → CoefficientJet α) : Jet α :=
  let c k := liftCoefficient s (data k)
  let a2 := amp.mul amp
  let h := t.mul ((c 4).add (a2.mul (c 5)))
  ((((c 0).sub (a2.mul (c 1))).sub ((a2.mul a2).mul (c 2))).sub
    ((amp.mul h).mul (c 3))).sub ((h.mul h).mul (Jet.const zero norm))

private theorem evaluateJet_contains {N : IntervalRat} {n : ℝ}
    {A T S : Jet IntervalRat} {a t s : Jet ℝ}
    {C : Fin 6 → CoefficientJet IntervalRat} {c : Fin 6 → CoefficientJet ℝ}
    (hn : n ∈ N) (ha : A.Contains a) (ht : T.Contains t) (hs : S.Contains s)
    (hc : ∀ k, (C k).Contains (c k)) :
    (evaluateJet (IntervalRat.singleton 0) N A T S C).Contains (evaluateJet 0 n a t s c) := by
  have hC (k : Fin 6) := hs.lift (hc k).1 (hc k).2.1 (hc k).2.2
  have h2 := ha.mul ha
  have h := ht.mul ((hC 4).add (h2.mul (hC 5)))
  exact ((((hC 0).sub (h2.mul (hC 1))).sub ((h2.mul h2).mul (hC 2))).sub
    ((ha.mul h).mul (hC 3))).sub ((h.mul h).mul (Jet.Contains.const hn))

def nodeJet (P : FiniteModel) (u : ℝ) (p : Point) : Jet ℝ :=
  evaluateJet 0 ((8*π)⁻¹) ((widthJet p).mul (Jet.const 0 (6/π)))
    (tangentJet u p) (radiusJet u p) (radialData P u (radius u p))

theorem nodeJet_value (P : FiniteModel) (u : ℝ) (p : Point) :
    (nodeJet P u p).value = P.integrand (p 0) (p 1) (p 2) u := by
  rw [integrand_eq]
  let c := coefficients P (radius u p) u
  let a := p 2 * (6/π)
  let t := tan (angle u p)
  let h := t * (c.tangent + (a*a)*c.tangent2)
  change c.base - (a*a)*c.width2 - ((a*a)*(a*a))*c.width4 - a*h*c.cross -
    h*h*(8*π)⁻¹ = evaluate c (6*p 2/π) t
  dsimp only [evaluate, h, a]
  ring

theorem nodeJet_valid (P : FiniteModel) (u : ℝ) (p : Point)
    (hd : p 0 ≠ 0) (hc : cos (angle u p) ≠ 0)
    (hr : RadialRegularAt P u (radius u p)) : Jet.ValidAt (nodeJet P u) p := by
  have hs := radius_valid u p hd hc
  have ht := tangent_valid u p hc
  have ha := (width_valid p).mul (Jet.ValidAt.const (p := p) (6/π))
  have hC (k : Fin 6) : Jet.ValidAt (fun q => liftCoefficient (radiusJet u q)
      (radialData P u (radius u q) k)) p := by
    exact hs.lift (hr k).1.hasDerivAt (hr k).2.hasDerivAt
  have h2 := ha.mul ha
  have h := ht.mul ((hC 4).add (h2.mul (hC 5)))
  exact ((((hC 0).sub (h2.mul (hC 1))).sub ((h2.mul h2).mul (hC 2))).sub
    ((ha.mul h).mul (hC 3))).sub ((h.mul h).mul (Jet.ValidAt.const ((8*π)⁻¹)))

private abbrev rat := IntervalRat.singleton

def intervalWidth (w : IntervalRat) : Jet IntervalRat :=
  Jet.affine (rat 0) w ![rat 0,rat 0,rat 1]

theorem intervalWidth_contains {w : IntervalRat} {p : Point} (hw : p 2 ∈ w) :
    (intervalWidth w).Contains (widthJet p) := by
  apply Jet.Contains.affine hw
  intro i
  have h0 : (0 : ℝ) ∈ rat 0 := by norm_num [IntervalRat.mem_def, IntervalRat.singleton]
  have h1 : (1 : ℝ) ∈ rat 1 := by norm_num [IntervalRat.mem_def, IntervalRat.singleton]
  fin_cases i <;> first | exact h0 | exact h1

/-- A box or slice can supply a sharper square operator with a soundness
proof. The other interval operations use exact rational endpoints. -/
def nodeIntervalJet (sq : IntervalRat → IntervalRat) (w u t s invD amp norm : IntervalRat)
    (C : Fin 6 → CoefficientJet IntervalRat) : Jet IntervalRat :=
  evaluateJet (rat 0) norm ((intervalWidth w).mul (Jet.const (rat 0) amp))
    (tangentFormula sq (rat 0) (rat 1) (rat 2) u t)
    (radiusFormula sq (rat 1) (rat 2) (rat 3) u s invD t) C

theorem nodeIntervalJet_contains {sq : IntervalRat → IntervalRat}
    (hsq : ∀ {x : ℝ} {I : IntervalRat}, x ∈ I → x^2 ∈ sq I)
    {w U T S D A N : IntervalRat} {C : Fin 6 → CoefficientJet IntervalRat}
    {P : FiniteModel} {u : ℝ} {p : Point}
    (hw : p 2 ∈ w) (hu : u ∈ U) (ht : tan (angle u p) ∈ T) (hs : radius u p ∈ S)
    (hd : (p 0)⁻¹ ∈ D) (ha : 6/π ∈ A) (hn : (8*π)⁻¹ ∈ N)
    (hC : ∀ k, (C k).Contains (radialData P u (radius u p) k)) :
    (nodeIntervalJet sq w U T S D A N C).Contains (nodeJet P u p) := by
  have h0 : (0 : ℝ) ∈ rat 0 := by norm_num [IntervalRat.mem_def, IntervalRat.singleton]
  have h1 : (1 : ℝ) ∈ rat 1 := by norm_num [IntervalRat.mem_def, IntervalRat.singleton]
  have h2 : (2 : ℝ) ∈ rat 2 := by norm_num [IntervalRat.mem_def, IntervalRat.singleton]
  have h3 : (3 : ℝ) ∈ rat 3 := by norm_num [IntervalRat.mem_def, IntervalRat.singleton]
  have htan : (tangentFormula sq (rat 0) (rat 1) (rat 2) U T).Contains (tangentJet u p) := by
    have hg : ∀ i : Fin 3, (![0,1,u] : Point) i ∈ (![rat 0,rat 1,U]) i := by
      intro i
      fin_cases i <;> first | exact h0 | exact h1 | exact hu
    exact (Jet.Contains.affine h0 hg).lift ht (IntervalRat.mem_add h1 (hsq ht))
      (IntervalRat.mem_mul (IntervalRat.mem_mul h2 ht) (IntervalRat.mem_add h1 (hsq ht)))
  have hrad : (radiusFormula sq (rat 1) (rat 2) (rat 3) U S D T).Contains (radiusJet u p) := by
    have hsd := IntervalRat.mem_mul (IntervalRat.mem_mul h2 hs) hd
    have hst := IntervalRat.mem_mul (IntervalRat.mem_mul h2 hs) ht
    have hsdt := IntervalRat.mem_mul (IntervalRat.mem_mul h2 hsd) ht
    have hstt := IntervalRat.mem_mul (IntervalRat.mem_mul h2 hs)
      (IntervalRat.mem_add h1 (IntervalRat.mem_mul h3 (hsq ht)))
    refine ⟨hs, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact hsd | exact hst | exact IntervalRat.mem_mul hst hu
    · intro i j
      fin_cases i <;> fin_cases j <;> first
        | exact IntervalRat.mem_mul (IntervalRat.mem_mul h2 hs) (hsq hd)
        | exact hstt
        | exact IntervalRat.mem_mul hstt (hsq hu)
        | exact hsdt
        | exact IntervalRat.mem_mul hsdt hu
        | exact IntervalRat.mem_mul hstt hu
  exact evaluateJet_contains hn ((intervalWidth_contains hw).mul (Jet.Contains.const ha))
    htan hrad hC

namespace Jet

/-- Left-to-right accumulation in the order of the Gauss nodes. -/
def sumFrom [Add α] (f : ι → Jet α) (a : Jet α) : List ι → Jet α
  | [] => a
  | i :: is => sumFrom f (a.add (f i)) is

theorem sumFrom_value {f : ι → Jet ℝ} {a : Jet ℝ} (l : List ι) :
    (sumFrom f a l).value = a.value + (l.map fun i => (f i).value).sum := by
  induction l generalizing a with
  | nil => simp [sumFrom]
  | cons i l ih => simp [sumFrom, ih, Jet.add, add_assoc]

theorem ValidAt.sumFrom {f : ι → Point → Jet ℝ} {a : Point → Jet ℝ} {p : Point}
    (l : List ι) (ha : ValidAt a p) (hf : ∀ i ∈ l, ValidAt (f i) p) :
    ValidAt (fun q => sumFrom (fun i => f i q) (a q) l) p := by
  induction l generalizing a with
  | nil => exact ha
  | cons i l ih =>
    exact ih (ha.add (hf i (by simp))) (fun j hj => hf j (by simp [hj]))

theorem Contains.sumFrom {F : ι → Jet IntervalRat} {f : ι → Jet ℝ}
    {X : Jet IntervalRat} {x : Jet ℝ} (l : List ι) (hx : X.Contains x)
    (hf : ∀ i ∈ l, (F i).Contains (f i)) : (sumFrom F X l).Contains (sumFrom f x l) := by
  induction l generalizing X x with
  | nil => exact hx
  | cons i l ih =>
    exact ih (hx.add (hf i (by simp))) (fun j hj => hf j (by simp [hj]))

theorem Symmetric.const {z x : α} : (Jet.const z x).Symmetric := fun _ _ => rfl

theorem Symmetric.affine {z x : α} {g : Fin 3 → α} : (Jet.affine z x g).Symmetric := fun _ _ => rfl

theorem Symmetric.add {a b : Jet ℝ} (ha : a.Symmetric) (hb : b.Symmetric) :
    (a.add b).Symmetric := fun i j => by simp only [Jet.add, ha i j, hb i j]

theorem Symmetric.sub {a b : Jet ℝ} (ha : a.Symmetric) (hb : b.Symmetric) :
    (a.sub b).Symmetric := fun i j => by simp only [Jet.sub, ha i j, hb i j]

theorem Symmetric.mul {a b : Jet ℝ} (ha : a.Symmetric) (hb : b.Symmetric) :
    (a.mul b).Symmetric := fun i j => by simp only [Jet.mul, ha i j, hb i j]; ring

theorem Symmetric.lift {a : Jet ℝ} (ha : a.Symmetric) (x y z : ℝ) :
    (a.lift x y z).Symmetric := fun i j => by simp only [Jet.lift, ha i j]; ring

theorem Symmetric.sumFrom {f : ι → Jet ℝ} {a : Jet ℝ} (l : List ι)
    (ha : a.Symmetric) (hf : ∀ i ∈ l, (f i).Symmetric) : (sumFrom f a l).Symmetric := by
  induction l generalizing a with
  | nil => exact ha
  | cons i l ih =>
    exact ih (ha.add (hf i (by simp))) (fun j hj => hf j (by simp [hj]))

end Jet

private theorem nodeJet_symm (P : FiniteModel) (u : ℝ) (p : Point) :
    (nodeJet P u p).Symmetric := by
  have hs : (radiusJet u p).Symmetric := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have ht : (tangentJet u p).Symmetric :=
    Jet.Symmetric.affine.lift (tan (angle u p)) _ _
  have ha : ((widthJet p).mul (Jet.const 0 (6/π))).Symmetric :=
    Jet.Symmetric.affine.mul Jet.Symmetric.const
  have hC (k : Fin 6) : (liftCoefficient (radiusJet u p) (radialData P u (radius u p) k)).Symmetric :=
    hs.lift _ _ _
  have a2 := ha.mul ha
  have h := ht.mul ((hC 4).add (a2.mul (hC 5)))
  exact ((((hC 0).sub (a2.mul (hC 1))).sub ((a2.mul a2).mul (hC 2))).sub
    ((ha.mul h).mul (hC 3))).sub ((h.mul h).mul Jet.Symmetric.const)

/-- Finite Gauss quadrature with the outer width, additive shift and all
derivatives propagated through their original operations. -/
def actionJet (P : FiniteModel) (p : Point) : Jet ℝ :=
  ((widthJet p).mul (Jet.sumFrom (fun i : Fin 96 =>
    (nodeJet P (Gauss.node i) p).mul (Jet.const 0 (Gauss.weight i)))
      (Jet.const 0 0) (List.ofFn id))).sub (Jet.const 0 P.gamma)

theorem actionJet_value (P : FiniteModel) (p : Point) :
    (actionJet P p).value = P.finiteAction (p 0) (p 1) (p 2) := by
  simp only [actionJet, Jet.sub, Jet.mul, Jet.const, Jet.sumFrom_value, nodeJet_value,
    widthJet, Jet.affine, List.map_ofFn, List.sum_ofFn, FiniteModel.finiteAction, zero_add,
    Function.comp_apply, id_eq]
  have h : (∑ i : Fin 96, P.integrand (p 0) (p 1) (p 2) (Gauss.node i) * Gauss.weight i) =
      ∑ i : Fin 96, Gauss.weight i * P.integrand (p 0) (p 1) (p 2) (Gauss.node i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]

theorem actionJet_symm (P : FiniteModel) (p : Point) : (actionJet P p).Symmetric := by
  refine (Jet.Symmetric.affine.mul (Jet.Symmetric.sumFrom _ Jet.Symmetric.const ?_)).sub
    Jet.Symmetric.const
  exact fun i _ => (nodeJet_symm P (Gauss.node i) p).mul Jet.Symmetric.const

def ActionRegularAt (P : FiniteModel) (p : Point) : Prop :=
  p 0 ≠ 0 ∧ ∀ i : Fin 96, cos (angle (Gauss.node i) p) ≠ 0 ∧
    RadialRegularAt P (Gauss.node i) (radius (Gauss.node i) p)

theorem actionJet_valid {P : FiniteModel} {p : Point} (hp : ActionRegularAt P p) :
    Jet.ValidAt (actionJet P) p := by
  refine ((width_valid p).mul (Jet.ValidAt.sumFrom _ (Jet.ValidAt.const _) ?_)).sub
    (Jet.ValidAt.const _)
  intro i _
  exact (nodeJet_valid P _ p hp.1 (hp.2 i).1 (hp.2 i).2).mul (Jet.ValidAt.const _)

/-- The input at each node can be the hull of all radial slices
intersecting that node's radius range. -/
def boxJet (w γ : IntervalRat) (W : Fin 96 → IntervalRat) (J : Fin 96 → Jet IntervalRat) :
    Jet IntervalRat :=
  ((intervalWidth w).mul (Jet.sumFrom (fun i => (J i).mul (Jet.const (rat 0) (W i)))
    (Jet.const (rat 0) (rat 0)) (List.ofFn id))).sub (Jet.const (rat 0) γ)

theorem boxJet_contains {P : FiniteModel} {p : Point} {w γ : IntervalRat}
    {W : Fin 96 → IntervalRat} {J : Fin 96 → Jet IntervalRat}
    (hw : p 2 ∈ w) (hγ : P.gamma ∈ γ) (hW : ∀ i, Gauss.weight i ∈ W i)
    (hJ : ∀ i, (J i).Contains (nodeJet P (Gauss.node i) p)) :
    (boxJet w γ W J).Contains (actionJet P p) := by
  have hz : (0 : ℝ) ∈ rat 0 := by norm_num [IntervalRat.mem_def, IntervalRat.singleton]
  exact ((intervalWidth_contains hw).mul
    (Jet.Contains.sumFrom _ (Jet.Contains.const hz) (fun i _ => (hJ i).mul
      (Jet.Contains.const (hW i))))).sub (Jet.Contains.const hγ)

def finiteValue (P : FiniteModel) (p : Point) : ℝ := P.finiteAction (p 0) (p 1) (p 2)

private theorem linear_unit (g : Point) (i : Fin 3) : Jet.linear g (unit i) = g i := by
  simp [Pi.single_apply, mul_ite]

theorem actionJet_gradient {P : FiniteModel} {p : Point} (hp : ActionRegularAt P p) (i : Fin 3) :
    (actionJet P p).grad i = fderiv ℝ (finiteValue P) p (unit i) := by
  have d := (actionJet_valid hp).1
  simp only [actionJet_value] at d
  unfold finiteValue
  rw [d.fderiv, linear_unit]

/-- Both orders of the mixed derivatives agree with the stored jet at
points with regular neighborhoods, including box boundary points. -/
theorem actionJet_hessian {P : FiniteModel} {p : Point}
    (hp : ∀ᶠ q in 𝓝 p, ActionRegularAt P q) (i j : Fin 3) :
    (actionJet P p).hess i j =
      fderiv ℝ (fun q => fderiv ℝ (finiteValue P) q (unit i)) p (unit j) := by
  have e := hp.mono fun q hq => (actionJet_gradient hq i).symm
  have d := ((actionJet_valid hp.self_of_nhds).2 i).congr_of_eventuallyEq e
  rw [d.fderiv, linear_unit]

theorem boxJet_physical {P : FiniteModel} {p : Point} {J : Jet IntervalRat}
    (hc : J.Contains (actionJet P p)) (hp : ∀ᶠ q in 𝓝 p, ActionRegularAt P q) :
    finiteValue P p ∈ J.value ∧ (∀ i, fderiv ℝ (finiteValue P) p (unit i) ∈ J.grad i) ∧
      ∀ i j, fderiv ℝ (fun q => fderiv ℝ (finiteValue P) q (unit i)) p (unit j) ∈ J.hess i j := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · simpa only [actionJet_value, finiteValue] using hc.1
  · rw [← actionJet_gradient hp.self_of_nhds]
    exact hc.2.1 i
  · rw [← actionJet_hessian hp]
    exact hc.2.2 i j

end Smale7.Fast.Profile.Param
