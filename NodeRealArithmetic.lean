/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeRealOps

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset

theorem real_horner (c : ℕ → ℝ) (x : ℝ) (j n : ℕ) :
    realArithmetic.horner c x j n = horner c x j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => exact congrArg (fun y => y*x+c j) (ih (j+1))

theorem real_multiple (x : ℝ) (n : ℕ) : realArithmetic.multiple x n = x^(n+1) := by
  induction n with
  | zero => simp [NodeArithmetic.multiple]
  | succ n ih => rw [pow_succ x (n+1)]; exact congrArg (·*x) ih

theorem real_sum (g : ℕ → ℝ) (n : ℕ) : realArithmetic.sum g n = ∑ k : Fin n,g k := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [NodeArithmetic.sum,realArithmetic]
  | succ n ih => rw [sum_range_succ]; exact congrArg (·+g n) ih

private theorem real_shifted (g : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    realArithmetic.shiftedSum g u n = u + ∑ k ∈ range n,g k := by
  induction n with
  | zero => simp [NodeArithmetic.shiftedSum]
  | succ n ih => rw [NodeArithmetic.shiftedSum,sum_range_succ,← add_assoc,← ih]; rfl

theorem real_triangle (g : ℕ → ℕ → ℝ) (n : ℕ) :
    realArithmetic.triangle g n = ∑ i : Fin n,∑ j : Fin n with j ≤ i,g i j := by
  have H (m : ℕ) : realArithmetic.triangle g m =
      ∑ i ∈ range m,∑ j ∈ range (i+1),g i j := by
    induction m with
    | zero => simp [NodeArithmetic.triangle,realArithmetic]
    | succ m ih => rw [NodeArithmetic.triangle,real_shifted,ih,Finset.sum_range_succ (fun i => ∑ j ∈ range (i+1),g i j)]
  rw [H,Finset.sum_range]
  apply sum_congr rfl
  intro i _
  have he : (range n).filter (fun j => j ≤ i.val) = range (i.val+1) := by
    ext k
    simp only [mem_filter,mem_range]
    have := i.isLt
    omega
  rw [← he,sum_filter,Finset.sum_range,sum_filter]
  rfl

def localParameters (v : ℕ → ℝ) : NodeParameters :=
  ⟨v 6,v 7,v 8,fun k => v (9+k),fun k => v (22+k),fun k => v (31+k.val),v 5,v 3,v 4⟩

def localSample (v : ℕ → ℝ) : QuadratureSample :=
  ⟨v 43,v 44,fun k => v (45+k.val),fun k => v (57+k.val)⟩

private theorem real_sign (k : ℕ) : (if k%2 = 0 then (-1:ℝ) else 1) = (-1:ℝ)^(k+1) := by
  rcases Nat.even_or_odd k with even | odd
  · simp [Nat.even_iff.mp even,pow_succ,even.neg_one_pow]
  · simp [Nat.odd_iff.mp odd,pow_succ,odd.neg_one_pow]

private theorem case_fin (a : ℝ) (g : ℕ → ℝ) (i : Fin 13) :
    (Nat.casesOn (motive:=fun _ => ℝ) i.val a g) = Fin.cases (motive:=fun _ => ℝ) a (fun k : Fin 12 => g k.val) i := by
  refine Fin.cases ?_ (fun k => ?_) i <;> rfl

private theorem order_fin (i : Fin 13) :
    (if i.val=0 then 2 else 6*i.val) = modeOrder i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · simp [modeOrder,harmonicOrder]

private theorem real_sq (x : ℝ) : realArithmetic.sq x = x^2 := by
  simp [realArithmetic,NodeArithmetic.sq,pow_two]

private theorem real_cube (x : ℝ) : realArithmetic.cube x = x^3 := by
  simp only [realArithmetic,NodeArithmetic.cube,Nat.cast_one,one_mul]
  ring

private theorem real_nat (n : ℕ) : realArithmetic.nat n = (n:ℝ) := rfl
private theorem real_minusOne : realArithmetic.minusOne = -1 := rfl
private theorem real_add (x y : ℝ) : realArithmetic.add x y = x+y := rfl
private theorem real_mul (x y : ℝ) : realArithmetic.mul x y = x*y := rfl
private theorem real_neg (x : ℝ) : realArithmetic.neg x = -x := rfl
private theorem real_div (x y : ℝ) : realArithmetic.div x y = x/y := by rfl
private theorem real_sub (x y : ℝ) : realArithmetic.sub x y = x-y := by rfl
private theorem real_sin (x : ℝ) : realArithmetic.sin x = Real.sin x := rfl
private theorem real_cos (x : ℝ) : realArithmetic.cos x = Real.cos x := rfl
private theorem real_log (x : ℝ) : realArithmetic.log x = Real.log x := rfl

set_option maxHeartbeats 2500000 in
theorem real_weighted (v : ℕ → ℝ) : realArithmetic.weighted v =
    (localParameters v).weighted (localSample v) (v 0) (v 1) (v 2) := by
  simp only [NodeArithmetic.weighted,NodeParameters.weighted,NodeParameters.modes,
    NodeParameters.trace,NodeParameters.product,NodeParameters.slope,differentiatedHorner,
    localParameters,localSample,real_triangle,real_sum,real_horner,real_multiple,real_cube,real_sq,
    real_sub,real_div,real_add,real_mul,real_neg,real_nat,real_minusOne,real_sin,real_cos,real_log,real_sign,case_fin,order_fin,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Fin.val_inj,harmonicOrder,apply_ite Nat.cast,neg_div]
  generalize (v 0/Real.cos (v 1+v 2*v 43))^2 = s
  generalize Real.sin (v 1+v 2*v 43)/Real.cos (v 1+v 2*v 43) = t
  rw [mul_comm 6 (v 2)]
  generalize v 2*6/v 6 = amp
  generalize horner (fun k => v (9+k)) (s-v 7) 0 12 = cv
  generalize horner (fun k => v (9+k)) (v 8-v 7) 0 12 = c0
  generalize horner (fun k => v (22+k)) (cv^2) 0 8 = sv
  generalize horner (fun k => v (22+k)) (c0^2) 0 8 = s0
  generalize -Real.log (cv*sv/(c0*s0))+v 6*(s-v 8) = f
  generalize Real.log s/2 = ls
  let rn (k : ℕ) := (s^3)^(k+1)*v (31+k)
  let ord (k : ℕ) := (6:ℝ)*((k:ℝ)+1)
  let D (k : ℕ) := rn k*((-1:ℝ)^(k+1)+amp^2*(v (45+k)-(-1:ℝ)^(k+1)))
  let E (k : ℕ) := -amp*ord k*rn k*v (57+k)
  have hrn (k : ℕ) : (s^3)^(k+1)*v (31+k) = rn k := rfl
  have hor (k : ℕ) : (6:ℝ)*((k:ℝ)+1) = ord k := rfl
  have hd₁ (k : ℕ) : rn k*(amp^2*(v (45+k)-(-1:ℝ)^(k+1))+(-1:ℝ)^(k+1)) = D k := by unfold D; ring
  have hd₂ (k : ℕ) : rn k*((-1:ℝ)^(k+1)+amp^2*(v (45+k)-(-1:ℝ)^(k+1))) = D k := rfl
  have he (k : ℕ) : -amp*ord k*rn k*v (57+k) = E k := rfl
  have hn (k : ℕ) : D k*ord k = ord k*D k := mul_comm ..
  have hs (k : ℕ) : rn k*ord k = ord k*rn k := mul_comm ..
  have hc (k : ℕ) : v (9+(k+1))*((k:ℝ)+1) = ((k:ℝ)+1)*v (9+(k+1)) := mul_comm ..
  have hp (k : ℕ) : v (22+(k+1))*((k:ℝ)+1) = ((k:ℝ)+1)*v (22+(k+1)) := mul_comm ..
  have horder (i : Fin 13) : (if i.val=0 then (2:ℝ) else 6*(i.val:ℝ)) = (modeOrder i:ℝ) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [modeOrder]
    · simp [modeOrder,harmonicOrder]
  simp only [hrn,hor,hd₁,hd₂,he,hn,hs,hc,hp,horder]
  generalize horner (fun k : ℕ => ((k:ℝ)+1)*v (9+(k+1))) (s-v 7) 0 11 = cs
  generalize horner (fun k : ℕ => ((k:ℝ)+1)*v (22+(k+1))) (cv^2) 0 7 = ss
  generalize (∑ k : Fin 12,D k.val) = dsum
  generalize (∑ k : Fin 12,ord k.val*D k.val) = nsum
  generalize (∑ k : Fin 12,ord k.val*rn k.val*v (57+k.val)) = sinesum
  generalize f-(-ls+v 6*s/2)-v 5-dsum = d0
  simp only [mul_comm cv 2,mul_comm s 2,mul_comm d0 2,mul_comm (v 6) 2]
  generalize (2*s*(v 6-cs*(1/cv+2*cv*ss/sv))+1-v 6*s-nsum-2*d0)*t+amp*sinesum = e0
  have hpairs (i j : Fin 13) (dr da : Fin 13 → ℝ) :
      ((dr i*((modeOrder i:ℝ)*modeOrder j)*dr j+da i*da j)*(if i=j then 1 else 2))/
        ((modeOrder i:ℝ)+modeOrder j) =
      (if i=j then 1 else 2)*((modeOrder i:ℝ)*modeOrder j*dr i*dr j+da i*da j)/
        ((modeOrder i:ℝ)+modeOrder j) := by ring
  simp only [mul_assoc,mul_left_comm,mul_comm]

end SphericalLogEnergy.Sector
