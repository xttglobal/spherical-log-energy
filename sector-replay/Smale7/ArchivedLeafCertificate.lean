/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.ArchivedInputMembership
import Smale7.SegmentCertificate

/-! Acceptance of the archived leaf bounds for the actual finite sector
function. The analytic constants and complete covering tree are separate. -/

namespace Smale7.C07

open Set LeanCert.Core LeanCert.Engine

def canonicalPrograms : Array ExpressionProgram :=
  #[sectorExpressionProgram, dualProgram sectorExpressionProgram,
    dualProgram (dualProgram sectorExpressionProgram),
    dualProgram (dualProgram (dualProgram sectorExpressionProgram))]

theorem canonicalPrograms_get (order : Nat) (horder : order ≤ 3) :
    canonicalPrograms[order]! = repeatedDual order sectorExpressionProgram := by
  interval_cases order <;> rfl

theorem sampleJet_correct (leaf : NumericLeaf) (centre : Bool)
    (constants : Nat → ℝ) (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : if centre then x = leafCentre leaf else LeafContains leaf x)
    (ds : List Nat) (hlen : ds.length ≤ 3) (hds : ∀ j ∈ ds, j < 3)
    (jet : Array IntervalDyadic)
    (hcheck : sampleJet canonicalPrograms (leafInput leaf centre) ds.toArray = .ok jet) :
    programDomain sectorExpressionProgram sectorInputCount (sectorEnv constants x) ∧
      runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput ∈ jet[0]! ∧
      higherDerivative (ds.map coordinateDirection)
        (fun w => runReal sectorProgram sectorInputCount w sectorOutput) (sectorEnv constants x) ∈
        jet[2 ^ ds.length - 1]! := by
  simp only [sampleJet, List.size_toArray, canonicalPrograms_get ds.length hlen] at hcheck
  cases hrun : runExpressionArray evaluationConfig (repeatedDual ds.length sectorExpressionProgram)
      (derivativeInput (leafInput leaf centre) ds.toArray) with
  | none => simp only [hrun] at hcheck; contradiction
  | some output =>
      simp only [hrun, Except.ok.injEq] at hcheck
      subst jet
      have h := checked_archived_jet evaluationConfig (by decide) leaf centre constants
        hconstants x hx ds hlen hds output hrun
      have hp : 0 < 2 ^ ds.length := pow_pos (by decide) _
      have hm : 2 ^ ds.length - 1 < 2 ^ ds.length := Nat.sub_lt hp (by decide)
      simpa [getElem!_pos, hp, hm] using h

#print axioms sampleJet_correct

theorem quadraticBound_checked (centre : ℚ) (g : Fin 3 → IntervalDyadic)
    (radius : Fin 3 → ℚ) (H : Symmetric3 IntervalDyadic) (lower : ℚ) (target : ℝ)
    (hcheck : quadraticBound centre g radius H = .ok lower)
    (hdiag : ∀ lambda, checkLowerMatrix H (diagonalMatrix lambda) scale = true →
      (diagonalLower centre g radius lambda : ℝ) ≤ target)
    (hplane : ∀ A L probe, checkLowerMatrix H A scale = true → checkLDL A L = true →
      (supportingLower centre g radius probe A : ℝ) ≤ target) :
    (lower : ℝ) ≤ target := by
  unfold quadraticBound at hcheck
  extract_lets lambda diagonal bxy bxz byz A u v q w r L seed finish choose after at hcheck
  split at hcheck
  · change Except.error "diagonal witness check failed" = Except.ok lower at hcheck
    contradiction
  · rename_i hd
    have hd' := hdiag lambda (by simpa using hd)
    dsimp only [after] at hcheck
    split at hcheck
    · change Except.error "matrix witness check failed" = Except.ok lower at hcheck
      contradiction
    · rename_i hm
      have hm' : checkLowerMatrix H A scale = true := by simpa using hm
      dsimp only [choose] at hcheck
      split at hcheck
      · have he : diagonal = lower := Except.ok.inj hcheck
        simpa only [← he] using hd'
      · split at hcheck
        · have he : diagonal = lower := Except.ok.inj hcheck
          simpa only [← he] using hd'
        · split at hcheck
          · have he : diagonal = lower := Except.ok.inj hcheck
            simpa only [← he] using hd'
          · split at hcheck
            · change Except.error "LDL witness check failed" = Except.ok lower at hcheck
              contradiction
            · rename_i hl
              have hl' : checkLDL A L = true := by simpa using hl
              have hb (computation : Except String (Array ℚ))
                  (he : (computation >>= fun probe =>
                    pure (max diagonal (supportingLower centre g radius (fun i => probe[i.val]!) A))) =
                    Except.ok lower) : (lower : ℝ) ≤ target := by
                cases computation with
                | error message =>
                    change Except.error message = Except.ok lower at he
                    contradiction
                | ok probe =>
                    have heq : max diagonal
                        (supportingLower centre g radius (fun i => probe[i.val]!) A) = lower :=
                      Except.ok.inj he
                    rw [← heq]
                    exact_mod_cast (max_le hd' (hplane A L (fun i => probe[i.val]!) hm' hl'))
              exact hb _ hcheck

#print axioms quadraticBound_checked

theorem quadraticBound_segment_sound (p : ExpressionProgram) (next index : Nat)
    (v : Nat → ℝ) (radius : Fin 3 → ℚ) (I : Symmetric3 IntervalDyadic)
    (centre : ℚ) (gradient : Fin 3 → IntervalDyadic) (d : Parameters3) (lower : ℚ)
    (hcheck : quadraticBound centre gradient radius I = .ok lower)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, programDomain p next (parameterEnv v (t • d)))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, (programHessian3 p next index v (t • d)).Enclosed I)
    (hc : (centre : ℝ) ≤ runExpressions p next v index)
    (hg : ∀ i, programGradient3 p next index v i ∈ gradient i)
    (hr : ∀ i, 0 ≤ radius i) (hd : InBox3 (fun i => (radius i : ℝ)) d) :
    (lower : ℝ) ≤ runExpressions p next (parameterEnv v d) index := by
  apply quadraticBound_checked centre gradient radius I lower _ hcheck
  · intro lambda hm
    exact checked_program_segment_diagonalLower p next index v radius lambda I scale centre
      gradient d hdom hH hm hc hg hd
  · intro A L probe hm hl
    exact checked_program_segment_supportingLower p next index v radius probe A L I scale centre
      gradient d hdom hH hm hl hc hg hr hd

theorem sampled_gradient (leaf : NumericLeaf) (centre : Bool)
    (constants : Nat → ℝ) (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : if centre then x = leafCentre leaf else LeafContains leaf x)
    (i : Fin 3) (jet : Array IntervalDyadic)
    (hcheck : sampleJet canonicalPrograms (leafInput leaf centre) #[i.val] = .ok jet) :
    programDomain sectorExpressionProgram sectorInputCount (sectorEnv constants x) ∧
      runExpressions sectorExpressionProgram sectorInputCount (sectorEnv constants x) sectorOutput ∈
        jet[0]! ∧
      directionalDerivative (embed3 (basis3 i))
        (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
        (sectorEnv constants x) ∈ jet[1]! := by
  have h := sampleJet_correct leaf centre constants hconstants x hx [i.val] (by simp)
    (by simp) jet hcheck
  simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reducePow, Nat.reduceSub, coordinateDirection_eq_embed, higherDerivative,
    sectorExpressionProgram, runExpressions_of_instructions] using h

def sampledMeanLower (leaf : NumericLeaf) (value : Array IntervalDyadic)
    (gradient : Fin 3 → Array IntervalDyadic) : ℚ :=
  value[0]!.lo.toRat - leaf.radius 0 * intervalDeviation (gradient 0)[1]! 0 -
    leaf.radius 1 * intervalDeviation (gradient 1)[1]! 0 -
    leaf.radius 2 * intervalDeviation (gradient 2)[1]! 0

theorem sampledMeanLower_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (hr : ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i)
    (value : Array IntervalDyadic) (gradient : Fin 3 → Array IntervalDyadic)
    (hvalue : sampleJet canonicalPrograms (leafInput leaf true) #[] = .ok value)
    (hgradient : ∀ i, sampleJet canonicalPrograms (leafInput leaf false) #[i.val] = .ok (gradient i)) :
    (sampledMeanLower leaf value gradient : ℝ) ≤
      runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  let v := sectorEnv constants (leafCentre leaf)
  let d := x - leafCentre leaf
  let bounds : Parameters3 := fun i => (intervalDeviation (gradient i)[1]! 0 : ℝ)
  have hj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :=
    sampled_gradient leaf false constants hconstants (leafCentre leaf + t • d)
      (leaf_segment_contains leaf x hc hx t ht) i (gradient i) (hgradient i)
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      programDomain sectorExpressionProgram sectorInputCount (parameterEnv v (t • d)) := by
    rw [← sectorEnv_parameter]
    exact (hj t ht 0).1
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
      |directionalDerivative (embed3 (basis3 i))
        (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
        (parameterEnv v (t • d))| ≤ bounds i := by
    rw [← sectorEnv_parameter]
    simpa using intervalDeviation_sound (gradient i)[1]! 0 _ (hj t ht i).2.2
  have hd := leaf_displacement_inBox leaf x hx hr
  have hm := program_segment_meanLower sectorExpressionProgram sectorInputCount sectorOutput v
    (leafRadius leaf) bounds d sectorWellFormed hdom hbound hd
  have hv := (sampleJet_correct leaf true constants hconstants (leafCentre leaf) rfl []
    (by simp) (by simp) value hvalue).2.1.1
  have hend : parameterEnv v d = sectorEnv constants x := by
    rw [← sectorEnv_parameter]
    exact congrArg (sectorEnv constants) (show leafCentre leaf + d = x by simp [d])
  rw [hend] at hm
  simp only [v, sectorExpressionProgram, runExpressions_of_instructions] at hm
  dsimp only [sampledMeanLower]
  push_cast
  dsimp only [bounds, leafRadius] at hm
  change (value[0]!.lo.toRat : ℝ) ≤ _ at hv
  nlinarith

#print axioms quadraticBound_segment_sound
#print axioms sampledMeanLower_sound

def hessianPair3 : Fin 6 → Fin 3 × Fin 3 :=
  ![(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]

theorem hessianPairs_at (k : Fin 6) :
    hessianPairs[k.val]! = #[(hessianPair3 k).1.val, (hessianPair3 k).2.val] := by
  fin_cases k <;> rfl

theorem sampled_hessian (leaf : NumericLeaf) (centre : Bool)
    (constants : Nat → ℝ) (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : if centre then x = leafCentre leaf else LeafContains leaf x)
    (k : Fin 6) (jet : Array IntervalDyadic)
    (hcheck : sampleJet canonicalPrograms (leafInput leaf centre) hessianPairs[k.val]! = .ok jet) :
    programDomain sectorExpressionProgram sectorInputCount (sectorEnv constants x) ∧
      higherDerivative [embed3 (basis3 (hessianPair3 k).1), embed3 (basis3 (hessianPair3 k).2)]
        (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
        (sectorEnv constants x) ∈ jet[3]! := by
  rw [hessianPairs_at] at hcheck
  have h := sampleJet_correct leaf centre constants hconstants x hx
    [(hessianPair3 k).1.val, (hessianPair3 k).2.val] (by simp)
    (by simp) jet hcheck
  refine ⟨h.1, ?_⟩
  simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, coordinateDirection_eq_embed,
    sectorExpressionProgram, runExpressions_of_instructions] using h.2.2

def sampledHessian (jets : Fin 6 → Array IntervalDyadic) : Symmetric3 IntervalDyadic :=
  ⟨(jets 0)[3]!, (jets 1)[3]!, (jets 2)[3]!, (jets 3)[3]!, (jets 4)[3]!, (jets 5)[3]!⟩

theorem sampledHessian_enclosed (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x)
    (jets : Fin 6 → Array IntervalDyadic)
    (hjets : ∀ k, sampleJet canonicalPrograms (leafInput leaf false) hessianPairs[k.val]! = .ok (jets k)) :
    (programHessian3 sectorExpressionProgram sectorInputCount sectorOutput
      (sectorEnv constants x) 0).Enclosed (sampledHessian jets) := by
  have h (k : Fin 6) := (sampled_hessian leaf false constants hconstants x hx k (jets k) (hjets k)).2
  simp only [programHessian3, parameterEnv_zero, Symmetric3.Enclosed, sampledHessian]
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

theorem sampledQuadraticLower_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (hr : ∀ i, 0 ≤ leaf.radius i)
    (hcover : ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i)
    (gradient : Fin 3 → Array IntervalDyadic) (hessian : Fin 6 → Array IntervalDyadic)
    (hg : ∀ i, sampleJet canonicalPrograms (leafInput leaf true) #[i.val] = .ok (gradient i))
    (hH : ∀ k, sampleJet canonicalPrograms (leafInput leaf false) hessianPairs[k.val]! = .ok (hessian k))
    (lower : ℚ)
    (hcheck : quadraticBound (gradient 2)[0]!.lo.toRat (fun i => (gradient i)[1]!)
      leaf.radius (sampledHessian hessian) = .ok lower) :
    (lower : ℝ) ≤ runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  let v := sectorEnv constants (leafCentre leaf)
  let d := x - leafCentre leaf
  have hg' (i : Fin 3) := sampled_gradient leaf true constants hconstants (leafCentre leaf) rfl
    i (gradient i) (hg i)
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      programDomain sectorExpressionProgram sectorInputCount (parameterEnv v (t • d)) := by
    rw [← sectorEnv_parameter]
    exact (sampled_hessian leaf false constants hconstants (leafCentre leaf + t • d)
      (leaf_segment_contains leaf x hc hx t ht) 0 (hessian 0) (hH 0)).1
  have hH' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (programHessian3 sectorExpressionProgram sectorInputCount sectorOutput
        v (t • d)).Enclosed (sampledHessian hessian) := by
    have h := sampledHessian_enclosed leaf constants hconstants (leafCentre leaf + t • d)
      (leaf_segment_contains leaf x hc hx t ht) hessian hH
    simpa only [programHessian3, parameterEnv_zero, sectorEnv_parameter] using h
  have h := quadraticBound_segment_sound sectorExpressionProgram sectorInputCount sectorOutput v
    leaf.radius (sampledHessian hessian) (gradient 2)[0]!.lo.toRat (fun i => (gradient i)[1]!) d
    lower hcheck hdom hH' (hg' 2).2.1.1 (fun i => (hg' i).2.2) hr
    (leaf_displacement_inBox leaf x hx hcover)
  have hend : parameterEnv v d = sectorEnv constants x := by
    rw [← sectorEnv_parameter]
    exact congrArg (sectorEnv constants) (show leafCentre leaf + d = x by simp [d])
  rw [hend] at h
  simpa only [sectorExpressionProgram, runExpressions_of_instructions] using h

#print axioms sampledQuadraticLower_sound

def thirdTriple3 : Fin 10 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),(0,2,2),(1,1,1),(1,1,2),(1,2,2),(2,2,2)]

theorem thirdTriples_at (k : Fin 10) :
    thirdTriples[k.val]! = #[(thirdTriple3 k).1.val,
      (thirdTriple3 k).2.1.val, (thirdTriple3 k).2.2.val] := by
  fin_cases k <;> rfl

def thirdSlot (i j k : Fin 3) : Fin 10 :=
  ⟨thirdIndex i.val j.val k.val, by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide⟩

theorem thirdTriple3_slot (i j k : Fin 3) :
    thirdTriple3 (thirdSlot i j k) = sortedTriple3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem sampled_third (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x) (k : Fin 10) (jet : Array IntervalDyadic)
    (hcheck : sampleJet canonicalPrograms (leafInput leaf false) thirdTriples[k.val]! = .ok jet) :
    programDomain sectorExpressionProgram sectorInputCount (sectorEnv constants x) ∧
      higherDerivative [embed3 (basis3 (thirdTriple3 k).1),
        embed3 (basis3 (thirdTriple3 k).2.1), embed3 (basis3 (thirdTriple3 k).2.2)]
        (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
        (sectorEnv constants x) ∈ jet[7]! := by
  rw [thirdTriples_at] at hcheck
  have h := sampleJet_correct leaf false constants hconstants x hx
    [(thirdTriple3 k).1.val, (thirdTriple3 k).2.1.val, (thirdTriple3 k).2.2.val]
    (by simp) (by simp) jet hcheck
  refine ⟨h.1, ?_⟩
  simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, coordinateDirection_eq_embed,
    sectorExpressionProgram, runExpressions_of_instructions] using h.2.2

theorem sampled_third_permuted (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x)
    (jets : Fin 10 → Array IntervalDyadic)
    (hjets : ∀ k, sampleJet canonicalPrograms (leafInput leaf false) thirdTriples[k.val]! = .ok (jets k))
    (i j k : Fin 3) :
    higherDerivative [embed3 (basis3 i), embed3 (basis3 j), embed3 (basis3 k)]
      (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
      (sectorEnv constants x) ∈ (jets (thirdSlot i j k))[7]! := by
  have h := sampled_third leaf constants hconstants x hx (thirdSlot i j k)
    (jets (thirdSlot i j k)) (hjets (thirdSlot i j k))
  have hs := higherDerivative_three_sorted sectorExpressionProgram sectorInputCount sectorOutput
    (sectorEnv constants x) 0 sectorWellFormed (by simpa using h.1) i j k
  simp only [parameterEnv_zero] at hs
  rw [hs, ← thirdTriple3_slot]
  exact h.2

def sampledThirdError (leaf : NumericLeaf) (jets : Fin 10 → Array IntervalDyadic) (k : Fin 6) : ℚ :=
  leaf.radius 0 * intervalDeviation (jets (thirdSlot (hessianPair3 k).1 (hessianPair3 k).2 0))[7]! 0 +
  leaf.radius 1 * intervalDeviation (jets (thirdSlot (hessianPair3 k).1 (hessianPair3 k).2 1))[7]! 0 +
  leaf.radius 2 * intervalDeviation (jets (thirdSlot (hessianPair3 k).1 (hessianPair3 k).2 2))[7]! 0

theorem sampled_hessian_variation (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (hcover : ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i)
    (third : Fin 10 → Array IntervalDyadic)
    (hthird : ∀ k, sampleJet canonicalPrograms (leafInput leaf false) thirdTriples[k.val]! = .ok (third k))
    (k : Fin 6) :
    |higherDerivative [embed3 (basis3 (hessianPair3 k).1), embed3 (basis3 (hessianPair3 k).2)]
        (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
        (sectorEnv constants x) -
      higherDerivative [embed3 (basis3 (hessianPair3 k).1), embed3 (basis3 (hessianPair3 k).2)]
        (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
        (sectorEnv constants (leafCentre leaf))| ≤ (sampledThirdError leaf third k : ℝ) := by
  let v := sectorEnv constants (leafCentre leaf)
  let d := x - leafCentre leaf
  let ds := [embed3 (basis3 (hessianPair3 k).1), embed3 (basis3 (hessianPair3 k).2)]
  let bounds : Parameters3 := fun j =>
    (intervalDeviation (third (thirdSlot (hessianPair3 k).1 (hessianPair3 k).2 j))[7]! 0 : ℝ)
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      programDomain sectorExpressionProgram sectorInputCount (parameterEnv v (t • d)) := by
    rw [← sectorEnv_parameter]
    exact (sampled_third leaf constants hconstants (leafCentre leaf + t • d)
      (leaf_segment_contains leaf x hc hx t ht) 0 (third 0) (hthird 0)).1
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
      |higherDerivative (ds ++ [embed3 (basis3 j)])
        (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
        (parameterEnv v (t • d))| ≤ bounds j := by
    rw [← sectorEnv_parameter]
    have hm := sampled_third_permuted leaf constants hconstants (leafCentre leaf + t • d)
      (leaf_segment_contains leaf x hc hx t ht) third hthird (hessianPair3 k).1 (hessianPair3 k).2 j
    simpa only [ds, List.cons_append, List.nil_append, Rat.cast_zero, sub_zero] using
      intervalDeviation_sound (third (thirdSlot (hessianPair3 k).1 (hessianPair3 k).2 j))[7]! 0 _ hm
  have h := higherDerivative_segment_variation ds sectorExpressionProgram sectorInputCount sectorOutput v
    (leafRadius leaf) bounds d sectorWellFormed hdom hbound (leaf_displacement_inBox leaf x hx hcover)
  have hend : parameterEnv v d = sectorEnv constants x := by
    rw [← sectorEnv_parameter]
    exact congrArg (sectorEnv constants) (show leafCentre leaf + d = x by simp [d])
  rw [hend] at h
  dsimp only [sampledThirdError]
  push_cast
  simpa only [v, ds, bounds, leafRadius, mul_comm] using h

def sampledTaylorEntry (leaf : NumericLeaf) (hessian : Fin 6 → Array IntervalDyadic)
    (third : Fin 10 → Array IntervalDyadic) (k : Fin 6) : IntervalDyadic :=
  interval ((hessian k)[3]!.lo.toRat - sampledThirdError leaf third k)
    ((hessian k)[3]!.hi.toRat + sampledThirdError leaf third k)

theorem sampledTaylorEntry_mem (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (hcover : ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i)
    (hessian : Fin 6 → Array IntervalDyadic) (third : Fin 10 → Array IntervalDyadic)
    (hH : ∀ k, sampleJet canonicalPrograms (leafInput leaf true) hessianPairs[k.val]! = .ok (hessian k))
    (hthird : ∀ k, sampleJet canonicalPrograms (leafInput leaf false) thirdTriples[k.val]! = .ok (third k))
    (k : Fin 6) :
    higherDerivative [embed3 (basis3 (hessianPair3 k).1), embed3 (basis3 (hessianPair3 k).2)]
      (fun w => runExpressions sectorExpressionProgram sectorInputCount w sectorOutput)
      (sectorEnv constants x) ∈ sampledTaylorEntry leaf hessian third k := by
  have hv := sampled_hessian_variation leaf constants hconstants x hc hx hcover third hthird k
  have hm := (sampled_hessian leaf true constants hconstants (leafCentre leaf) rfl k
    (hessian k) (hH k)).2
  rw [abs_le] at hv
  apply mem_interval
  · push_cast
    linarith [hm.1, hv.1]
  · push_cast
    linarith [hm.2, hv.2]

#print axioms sampledTaylorEntry_mem

def sampledTaylorHessian (leaf : NumericLeaf) (hessian : Fin 6 → Array IntervalDyadic)
    (third : Fin 10 → Array IntervalDyadic) : Symmetric3 IntervalDyadic :=
  ⟨sampledTaylorEntry leaf hessian third 0, sampledTaylorEntry leaf hessian third 1,
    sampledTaylorEntry leaf hessian third 2, sampledTaylorEntry leaf hessian third 3,
    sampledTaylorEntry leaf hessian third 4, sampledTaylorEntry leaf hessian third 5⟩

theorem sampledTaylorHessian_enclosed (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (hcover : ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i)
    (hessian : Fin 6 → Array IntervalDyadic) (third : Fin 10 → Array IntervalDyadic)
    (hH : ∀ k, sampleJet canonicalPrograms (leafInput leaf true) hessianPairs[k.val]! = .ok (hessian k))
    (hthird : ∀ k, sampleJet canonicalPrograms (leafInput leaf false) thirdTriples[k.val]! = .ok (third k)) :
    (programHessian3 sectorExpressionProgram sectorInputCount sectorOutput
      (sectorEnv constants x) 0).Enclosed (sampledTaylorHessian leaf hessian third) := by
  have h (k : Fin 6) := sampledTaylorEntry_mem leaf constants hconstants x hc hx hcover
    hessian third hH hthird k
  simp only [programHessian3, parameterEnv_zero, Symmetric3.Enclosed, sampledTaylorHessian]
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

theorem sampledTaylorLower_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (hr : ∀ i, 0 ≤ leaf.radius i)
    (hcover : ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i)
    (gradient : Fin 3 → Array IntervalDyadic) (hessian : Fin 6 → Array IntervalDyadic)
    (third : Fin 10 → Array IntervalDyadic)
    (hg : ∀ i, sampleJet canonicalPrograms (leafInput leaf true) #[i.val] = .ok (gradient i))
    (hH : ∀ k, sampleJet canonicalPrograms (leafInput leaf true) hessianPairs[k.val]! = .ok (hessian k))
    (hthird : ∀ k, sampleJet canonicalPrograms (leafInput leaf false) thirdTriples[k.val]! = .ok (third k))
    (lower : ℚ)
    (hcheck : quadraticBound (gradient 2)[0]!.lo.toRat (fun i => (gradient i)[1]!)
      leaf.radius (sampledTaylorHessian leaf hessian third) = .ok lower) :
    (lower : ℝ) ≤ runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  let v := sectorEnv constants (leafCentre leaf)
  let d := x - leafCentre leaf
  have hg' (i : Fin 3) := sampled_gradient leaf true constants hconstants (leafCentre leaf) rfl
    i (gradient i) (hg i)
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      programDomain sectorExpressionProgram sectorInputCount (parameterEnv v (t • d)) := by
    rw [← sectorEnv_parameter]
    exact (sampled_third leaf constants hconstants (leafCentre leaf + t • d)
      (leaf_segment_contains leaf x hc hx t ht) 0 (third 0) (hthird 0)).1
  have hH' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (programHessian3 sectorExpressionProgram sectorInputCount sectorOutput
        v (t • d)).Enclosed (sampledTaylorHessian leaf hessian third) := by
    have h := sampledTaylorHessian_enclosed leaf constants hconstants (leafCentre leaf + t • d) hc
      (leaf_segment_contains leaf x hc hx t ht) hcover hessian third hH hthird
    simpa only [programHessian3, parameterEnv_zero, sectorEnv_parameter] using h
  have h := quadraticBound_segment_sound sectorExpressionProgram sectorInputCount sectorOutput v
    leaf.radius (sampledTaylorHessian leaf hessian third) (gradient 2)[0]!.lo.toRat
    (fun i => (gradient i)[1]!) d lower hcheck hdom hH' (hg' 2).2.1.1
    (fun i => (hg' i).2.2) hr (leaf_displacement_inBox leaf x hx hcover)
  have hend : parameterEnv v d = sectorEnv constants x := by
    rw [← sectorEnv_parameter]
    exact congrArg (sectorEnv constants) (show leafCentre leaf + d = x by simp [d])
  rw [hend] at h
  simpa only [sectorExpressionProgram, runExpressions_of_instructions] using h

#print axioms sampledTaylorLower_sound

def leafGeometryCheck (leaf : NumericLeaf) : Bool :=
  (List.finRange 3).all fun i => leaf.lo i ≤ leaf.centre i &&
    leaf.centre i ≤ leaf.hi i && 0 ≤ leaf.radius i &&
    leaf.centre i - leaf.lo i ≤ leaf.radius i && leaf.hi i - leaf.centre i ≤ leaf.radius i

theorem leafGeometryCheck_sound (leaf : NumericLeaf) (hcheck : leafGeometryCheck leaf = true) :
    LeafContains leaf (leafCentre leaf) ∧ (∀ i, 0 ≤ leaf.radius i) ∧
      ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧ leaf.hi i - leaf.centre i ≤ leaf.radius i := by
  have h : ∀ i, leaf.lo i ≤ leaf.centre i ∧ leaf.centre i ≤ leaf.hi i ∧
      0 ≤ leaf.radius i ∧ leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i := by
    simpa [leafGeometryCheck, List.all_eq_true, and_assoc] using hcheck
  refine ⟨?_, fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩
  intro i
  change (leaf.lo i : ℝ) ≤ (leaf.centre i : ℝ) ∧ (leaf.centre i : ℝ) ≤ (leaf.hi i : ℝ)
  constructor
  · exact_mod_cast (h i).1
  · exact_mod_cast (h i).2.1

theorem replayLeaf_geometryCheck (leaf : NumericLeaf) (lower : ℚ)
    (hcheck : replayLeaf canonicalPrograms leaf = .ok lower) : leafGeometryCheck leaf = true := by
  by_contra hf
  have hf' : leafGeometryCheck leaf = false := by simpa using hf
  unfold leafGeometryCheck at hf'
  have he : replayLeaf canonicalPrograms leaf = .error "invalid centre or radius" := by
    simp only [replayLeaf, hf', Bool.not_false, ↓reduceIte]
    rfl
  rw [he] at hcheck
  contradiction

def meanReplay (leaf : NumericLeaf) : Except String ℚ := do
  let value ← sampleJet canonicalPrograms (leafInput leaf true) #[]
  let g0 ← sampleJet canonicalPrograms (leafInput leaf false) #[0]
  let g1 ← sampleJet canonicalPrograms (leafInput leaf false) #[1]
  let g2 ← sampleJet canonicalPrograms (leafInput leaf false) #[2]
  return sampledMeanLower leaf value ![g0,g1,g2]

theorem replayLeaf_M_eq (leaf : NumericLeaf) (hgeo : leafGeometryCheck leaf = true)
    (hkind : leaf.kind = "M") : replayLeaf canonicalPrograms leaf = meanReplay leaf := by
  have hf : List.finRange 3 = [0,1,2] := rfl
  unfold leafGeometryCheck at hgeo
  simp only [replayLeaf, hgeo, hkind]
  simp [meanReplay, sampledMeanLower, hf]

#print axioms replayLeaf_M_eq

theorem except_bind_ok {α β ε : Type} (computation : Except ε α) (f : α → Except ε β)
    (result : β) (h : (computation >>= f) = .ok result) :
    ∃ value, computation = .ok value ∧ f value = .ok result := by
  cases computation with
  | error message =>
      change Except.error message = Except.ok result at h
      contradiction
  | ok value => exact ⟨value, rfl, h⟩

theorem replayLeaf_M_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x) (hkind : leaf.kind = "M")
    (lower : ℚ) (hcheck : replayLeaf canonicalPrograms leaf = .ok lower) :
    (lower : ℝ) ≤ runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  have hgeo := replayLeaf_geometryCheck leaf lower hcheck
  rcases leafGeometryCheck_sound leaf hgeo with ⟨hc, _, hcover⟩
  rw [replayLeaf_M_eq leaf hgeo hkind] at hcheck
  unfold meanReplay at hcheck
  rcases except_bind_ok _ _ _ hcheck with ⟨value, hv, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨g0, hg0, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨g1, hg1, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨g2, hg2, hcheck⟩
  have he : sampledMeanLower leaf value ![g0,g1,g2] = lower := Except.ok.inj hcheck
  rw [← he]
  apply sampledMeanLower_sound leaf constants hconstants x hc hx hcover value ![g0,g1,g2] hv
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

theorem replayLeaf_V_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x) (hkind : leaf.kind = "V")
    (lower : ℚ) (hcheck : replayLeaf canonicalPrograms leaf = .ok lower) :
    (lower : ℝ) ≤ runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  have hgeo := replayLeaf_geometryCheck leaf lower hcheck
  unfold leafGeometryCheck at hgeo
  have he : replayLeaf canonicalPrograms leaf =
      (sampleJet canonicalPrograms (leafInput leaf false) #[] >>= fun jet => pure jet[0]!.lo.toRat) := by
    simp only [replayLeaf, hgeo, hkind]
    simp
  rw [he] at hcheck
  rcases except_bind_ok _ _ _ hcheck with ⟨jet, hj, hcheck⟩
  have heq : jet[0]!.lo.toRat = lower := Except.ok.inj hcheck
  rw [← heq]
  exact (sampleJet_correct leaf false constants hconstants x hx [] (by simp) (by simp) jet hj).2.1.1

theorem forIn_hessianPairs {β : Type} {m : Type → Type} [Monad m]
    (b : β) (f : Array Nat → β → m (ForInStep β)) :
    forIn hessianPairs b f = forIn [#[0,0],#[1,1],#[2,2],#[0,1],#[0,2],#[1,2]] b f := by
  rw [← Array.forIn_toList]
  rfl

theorem gradient_lookup (g0 g1 g2 : Array IntervalDyadic) :
    (fun i : Fin 3 => #[g0[1]!,g1[1]!,g2[1]!][i.val]!) =
      (fun i : Fin 3 => (![g0,g1,g2] i)[1]!) := by
  funext i
  fin_cases i <;> rfl

theorem gradient_lookup_list (g0 g1 g2 : Array IntervalDyadic) :
    (fun i : Fin 3 => [g0[1]!,g1[1]!,g2[1]!][i.val]) =
      (fun i : Fin 3 => (![g0,g1,g2] i)[1]!) := by
  funext i
  fin_cases i <;> rfl

def quadraticReplay (leaf : NumericLeaf) : Except String ℚ := do
  let g0 ← sampleJet canonicalPrograms (leafInput leaf true) #[0]
  let g1 ← sampleJet canonicalPrograms (leafInput leaf true) #[1]
  let g2 ← sampleJet canonicalPrograms (leafInput leaf true) #[2]
  let h0 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,0]
  let h1 ← sampleJet canonicalPrograms (leafInput leaf false) #[1,1]
  let h2 ← sampleJet canonicalPrograms (leafInput leaf false) #[2,2]
  let h3 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,1]
  let h4 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,2]
  let h5 ← sampleJet canonicalPrograms (leafInput leaf false) #[1,2]
  quadraticBound g2[0]!.lo.toRat (fun i => (![g0,g1,g2] i)[1]!) leaf.radius
    (sampledHessian ![h0,h1,h2,h3,h4,h5])

theorem replayLeaf_Q_eq (leaf : NumericLeaf) (hgeo : leafGeometryCheck leaf = true)
    (hkind : leaf.kind = "Q") : replayLeaf canonicalPrograms leaf = quadraticReplay leaf := by
  have hf : List.finRange 3 = [0,1,2] := rfl
  unfold leafGeometryCheck at hgeo
  simp only [replayLeaf, hgeo, hkind]
  simp only [forIn_hessianPairs]
  simp [quadraticReplay, hf, asSymmetric, sampledHessian]
  all_goals simp only [gradient_lookup_list]

#print axioms replayLeaf_V_sound
#print axioms replayLeaf_M_sound
#print axioms replayLeaf_Q_eq

theorem replayLeaf_Q_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x) (hkind : leaf.kind = "Q")
    (lower : ℚ) (hcheck : replayLeaf canonicalPrograms leaf = .ok lower) :
    (lower : ℝ) ≤ runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  have hgeo := replayLeaf_geometryCheck leaf lower hcheck
  rcases leafGeometryCheck_sound leaf hgeo with ⟨hc, hr, hcover⟩
  rw [replayLeaf_Q_eq leaf hgeo hkind] at hcheck
  unfold quadraticReplay at hcheck
  rcases except_bind_ok _ _ _ hcheck with ⟨g0, hg0, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨g1, hg1, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨g2, hg2, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a0, ha0, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a1, ha1, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a2, ha2, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a3, ha3, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a4, ha4, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a5, ha5, hcheck⟩
  refine sampledQuadraticLower_sound leaf constants hconstants x hc hx hr hcover
    ![g0,g1,g2] ![a0,a1,a2,a3,a4,a5] ?_ ?_ lower hcheck
  · intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  · intro i
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
    · exact ha4
    · exact ha5

theorem forIn_thirdTriples {β : Type} {m : Type → Type} [Monad m]
    (b : β) (f : Array Nat → β → m (ForInStep β)) :
    forIn thirdTriples b f =
      forIn [#[0,0,0],#[0,0,1],#[0,0,2],#[0,1,1],#[0,1,2],#[0,2,2],#[1,1,1],#[1,1,2],#[1,2,2],#[2,2,2]] b f := by
  rw [← Array.forIn_toList]
  rfl

def taylorReplay (leaf : NumericLeaf) : Except String ℚ := do
  let g0 ← sampleJet canonicalPrograms (leafInput leaf true) #[0]
  let g1 ← sampleJet canonicalPrograms (leafInput leaf true) #[1]
  let g2 ← sampleJet canonicalPrograms (leafInput leaf true) #[2]
  let t0 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,0,0]
  let t1 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,0,1]
  let t2 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,0,2]
  let t3 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,1,1]
  let t4 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,1,2]
  let t5 ← sampleJet canonicalPrograms (leafInput leaf false) #[0,2,2]
  let t6 ← sampleJet canonicalPrograms (leafInput leaf false) #[1,1,1]
  let t7 ← sampleJet canonicalPrograms (leafInput leaf false) #[1,1,2]
  let t8 ← sampleJet canonicalPrograms (leafInput leaf false) #[1,2,2]
  let t9 ← sampleJet canonicalPrograms (leafInput leaf false) #[2,2,2]
  let a0 ← sampleJet canonicalPrograms (leafInput leaf true) #[0,0]
  let a1 ← sampleJet canonicalPrograms (leafInput leaf true) #[1,1]
  let a2 ← sampleJet canonicalPrograms (leafInput leaf true) #[2,2]
  let a3 ← sampleJet canonicalPrograms (leafInput leaf true) #[0,1]
  let a4 ← sampleJet canonicalPrograms (leafInput leaf true) #[0,2]
  let a5 ← sampleJet canonicalPrograms (leafInput leaf true) #[1,2]
  quadraticBound g2[0]!.lo.toRat (fun i => (![g0,g1,g2] i)[1]!) leaf.radius
    (sampledTaylorHessian leaf ![a0,a1,a2,a3,a4,a5] ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9])

set_option maxRecDepth 2048 in
theorem replayLeaf_T_eq (leaf : NumericLeaf) (hgeo : leafGeometryCheck leaf = true)
    (hkind : leaf.kind = "T") : replayLeaf canonicalPrograms leaf = taylorReplay leaf := by
  have hf : List.finRange 3 = [0,1,2] := rfl
  unfold leafGeometryCheck at hgeo
  simp only [replayLeaf, hgeo, hkind]
  simp only [forIn_hessianPairs, forIn_thirdTriples]
  simp [taylorReplay, hf, asSymmetric, sampledTaylorHessian, sampledTaylorEntry,
    sampledThirdError, thirdSlot, thirdIndex, hessianPair3]
  all_goals simp only [gradient_lookup_list]

#print axioms replayLeaf_Q_sound
#print axioms replayLeaf_T_eq

theorem replayLeaf_T_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x) (hkind : leaf.kind = "T")
    (lower : ℚ) (hcheck : replayLeaf canonicalPrograms leaf = .ok lower) :
    (lower : ℝ) ≤ runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  have hgeo := replayLeaf_geometryCheck leaf lower hcheck
  rcases leafGeometryCheck_sound leaf hgeo with ⟨hc, hr, hcover⟩
  rw [replayLeaf_T_eq leaf hgeo hkind] at hcheck
  unfold taylorReplay at hcheck
  rcases except_bind_ok _ _ _ hcheck with ⟨g0, hg0, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨g1, hg1, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨g2, hg2, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t0, ht0, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t1, ht1, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t2, ht2, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t3, ht3, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t4, ht4, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t5, ht5, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t6, ht6, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t7, ht7, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t8, ht8, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨t9, ht9, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a0, ha0, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a1, ha1, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a2, ha2, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a3, ha3, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a4, ha4, hcheck⟩
  rcases except_bind_ok _ _ _ hcheck with ⟨a5, ha5, hcheck⟩
  refine sampledTaylorLower_sound leaf constants hconstants x hc hx hr hcover
    ![g0,g1,g2] ![a0,a1,a2,a3,a4,a5] ![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9] ?_ ?_ ?_ lower hcheck
  · intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  · intro i
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
    · exact ha4
    · exact ha5
  · intro i
    fin_cases i
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
    · exact ht6
    · exact ht7
    · exact ht8
    · exact ht9

/-- Every successful numeric leaf replay bounds the actual finite sector
function at every point in the original archived box. -/
theorem replayLeaf_sound (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x)
    (lower : ℚ) (hcheck : replayLeaf canonicalPrograms leaf = .ok lower) :
    (lower : ℝ) ≤ runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  by_cases hV : leaf.kind = "V"
  · exact replayLeaf_V_sound leaf constants hconstants x hx hV lower hcheck
  by_cases hM : leaf.kind = "M"
  · exact replayLeaf_M_sound leaf constants hconstants x hx hM lower hcheck
  by_cases hQ : leaf.kind = "Q"
  · exact replayLeaf_Q_sound leaf constants hconstants x hx hQ lower hcheck
  by_cases hT : leaf.kind = "T"
  · exact replayLeaf_T_sound leaf constants hconstants x hx hT lower hcheck
  have hgeo := replayLeaf_geometryCheck leaf lower hcheck
  unfold leafGeometryCheck at hgeo
  simp only [replayLeaf, hgeo, Bool.not_true, Bool.false_eq_true, beq_iff_eq,
    hV, hM, hQ, hT, ↓reduceIte] at hcheck
  rcases except_bind_ok _ _ _ hcheck with ⟨result, _, hcheck⟩
  change Except.error "unexpected leaf kind" = Except.ok lower at hcheck
  exact nomatch hcheck

theorem replayLeaf_recorded_lower (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : LeafContains leaf x)
    (lower threshold : ℚ) (hcheck : replayLeaf canonicalPrograms leaf = .ok lower)
    (hrecord : threshold < (Int.floor (lower * 2 ^ 80) : ℚ) / 2 ^ 80) :
    (threshold : ℝ) < runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput := by
  have hfloor : (Int.floor (lower * 2 ^ 80) : ℚ) ≤ lower * 2 ^ 80 := Int.floor_le _
  have hround : (Int.floor (lower * 2 ^ 80) : ℚ) / 2 ^ 80 ≤ lower :=
    (div_le_iff₀ (by positivity)).2 hfloor
  have hpositive : (threshold : ℝ) < (lower : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hrecord hround)
  exact lt_of_lt_of_le hpositive (replayLeaf_sound leaf constants hconstants x hx lower hcheck)

#print axioms replayLeaf_T_sound
#print axioms replayLeaf_sound
#print axioms replayLeaf_recorded_lower



end Smale7.C07
