/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JetTrace

namespace SectorJet
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine
attribute [local irreducible] wholeSector

private theorem expressionSize {a b : ℕ} (p : ProgramBlock a b) :
    a + (p.code.map Instruction.toExpression).length = b := by
  rw [List.length_map]
  exact p.next_eq

def register (W : ℕ → IntervalDyadic) (order i : ℕ) (s : Instruction) :=
  check W (2^order*i) (liftCode order [s])

theorem of_registers (W : ℕ → IntervalDyadic) (order : ℕ) (p : Program) (a : ℕ)
    (h : ∀ i, a ≤ i → i < a+p.length → register W order i (gateAt p a i) = true) :
    check W (2^order*a) (liftCode order p) = true := by
  induction p generalizing a with
  | nil =>
    have he (k : ℕ) : repeatedDual k [] = [] := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    simp [liftCode,he,check]
  | cons s p ih =>
    have head := h a le_rfl (by simp)
    simp only [gateAt,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] at head
    have tail : check W (2^order*(a+1)) (liftCode order p) = true := by
      apply ih
      intro i hi he
      have idx : i-a = (i-(a+1))+1 := by omega
      simpa only [gateAt,idx,List.getElem?_cons_succ] using
        h i (by omega) (by simp only [List.length_cons]; omega)
    change check W _ (repeatedDual order (([s].map Instruction.toExpression) ++
      p.map Instruction.toExpression)) = true
    rw [expand_append,check_append,expanded_length]
    simp only [List.length_map,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.mul_one,← Nat.mul_succ,Bool.and_eq_true]
    exact ⟨head,tail⟩

theorem of_lookup (W : ℕ → IntervalDyadic) (order : ℕ) {a b : ℕ} (p : ProgramBlock a b)
    (tab : GateLookup p) (h : ∀ i, a ≤ i → i < b → register W order i (tab.read i) = true) :
    checkedBlock W order p := by
  apply of_registers
  intro i ha hi
  rw [p.next_eq] at hi
  rw [tab.correct i ha hi]
  exact h i ha hi

def resultJet (W : ℕ → IntervalDyadic) (ds : Array ℕ) :=
  Array.ofFn fun k : Fin (2^ds.size) => W (2^ds.size*sectorOutput+k.val)

theorem sample_of_block (leaf : NumericLeaf) (centre : Bool) (ds : Array ℕ) (hlen : ds.size ≤ 3)
    (W : ℕ → IntervalDyadic)
    (hi : agrees W (derivativeInput (leafInput leaf centre) ds))
    (hc : checkedBlock W ds.size wholeSector) :
    sampleJet canonicalPrograms (leafInput leaf centre) ds = .ok (resultJet W ds) := by
  let a := derivativeInput (leafInput leaf centre) ds
  have ha : a.size = 2^ds.size*sectorInputCount := by
    simp only [a,derivativeInput_size,leafInput_size]
  have hw := repeatedDual_wellFormed ds.size sectorExpressionProgram sectorInputCount sectorWellFormed
  rw [repeatedInputCount_mul,← ha] at hw
  have hc' : check W a.size (repeatedDual ds.size sectorExpressionProgram) = true := by
    rw [ha]
    exact hc
  obtain ⟨out,hr,hs,ho⟩ := run_of_checked W _ a hi hw hc'
  change runExpressionArray evaluationConfig (repeatedDual ds.size sectorExpressionProgram)
    (derivativeInput (leafInput leaf centre) ds) = some out at hr
  simp only [sampleJet,canonicalPrograms_get _ hlen,hr,resultJet]
  apply congrArg Except.ok
  apply congrArg Array.ofFn
  funext k
  apply ho
  have hp : sectorInputCount + sectorExpressionProgram.length = 94840 :=
    expressionSize wholeSector
  rw [hs,ha,expanded_length,← Nat.mul_add,hp]
  have bound : 2^ds.size*sectorOutput+k.val < 2^ds.size*(sectorOutput+1) := by
    rw [Nat.mul_succ]
    omega
  exact bound

end SectorJet
