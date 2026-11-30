/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.Generated.SectorProgram
namespace Smale7.C07
open Finset
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
def sumRegister (i : ℕ) : ℕ := (#[2587,3731,4690,5649,6608,7567,8526,9485,10444,11403,12362,13321,14280,15239,16198,17157,18116,19075,20034,20993,21952,22911,23870,24829,25788,26747,27706,28665,29624,30583,31542,32501,33460,34419,35378,36337,37296,38255,39214,40173,41132,42091,43050,44009,44968,45927,46886,47845,48804,49763,50722,51681,52640,53599,54558,55517,56476,57435,58394,59353,60312,61271,62230,63189,64148,65107,66066,67025,67984,68943,69902,70861,71820,72779,73738,74697,75656,76615,77574,78533,79492,80451,81410,82369,83328,84287,85246,86205,87164,88123,89082,90041,91000,91959,92918,93877,94836]:Array ℕ)[i]!
def nodeRegister (i : ℕ) : ℕ := (#[3730,4689,5648,6607,7566,8525,9484,10443,11402,12361,13320,14279,15238,16197,17156,18115,19074,20033,20992,21951,22910,23869,24828,25787,26746,27705,28664,29623,30582,31541,32500,33459,34418,35377,36336,37295,38254,39213,40172,41131,42090,43049,44008,44967,45926,46885,47844,48803,49762,50721,51680,52639,53598,54557,55516,56475,57434,58393,59352,60311,61270,62229,63188,64147,65106,66065,67024,67983,68942,69901,70860,71819,72778,73737,74696,75655,76614,77573,78532,79491,80450,81409,82368,83327,84286,85245,86204,87163,88122,89081,90040,90999,91958,92917,93876,94835]:Array ℕ)[i]!

private def matchesGate (i : ℕ) (s : Instruction) : Bool :=
  decide (2541 ≤ i ∧ i < 94840 ∧ (sectorLookup.read i).toExpression = s.toExpression)

private theorem gateValue {i : ℕ} {s : Instruction} (h : matchesGate i s = true) (v : ℕ → ℝ) :
    runReal sectorProgram 2541 v i = s.toExpression.eval (runReal sectorProgram 2541 v) := by
  obtain ⟨ha,hb,hs⟩ := of_decide_eq_true h
  exact (runReal_gate _ 2541 v wholeSector.valid ha (wholeSector.next_eq.symm ▸ hb)).trans
    (congrArg (fun e : Smale7.Expression => e.eval (runReal sectorProgram 2541 v))
      ((congrArg Instruction.toExpression (sectorLookup.correct i ha hb)).trans hs))

private def additionAt (i : ℕ) :=
  matchesGate (sumRegister (i+1)) (.add (sumRegister i) (nodeRegister i))

private theorem sums0 : ∀ i : Fin 8, additionAt (0+i.val) = true := by decide +kernel
private theorem sums8 : ∀ i : Fin 8, additionAt (8+i.val) = true := by decide +kernel
private theorem sums16 : ∀ i : Fin 8, additionAt (16+i.val) = true := by decide +kernel
private theorem sums24 : ∀ i : Fin 8, additionAt (24+i.val) = true := by decide +kernel
private theorem sums32 : ∀ i : Fin 8, additionAt (32+i.val) = true := by decide +kernel
private theorem sums40 : ∀ i : Fin 8, additionAt (40+i.val) = true := by decide +kernel
private theorem sums48 : ∀ i : Fin 8, additionAt (48+i.val) = true := by decide +kernel
private theorem sums56 : ∀ i : Fin 8, additionAt (56+i.val) = true := by decide +kernel
private theorem sums64 : ∀ i : Fin 8, additionAt (64+i.val) = true := by decide +kernel
private theorem sums72 : ∀ i : Fin 8, additionAt (72+i.val) = true := by decide +kernel
private theorem sums80 : ∀ i : Fin 8, additionAt (80+i.val) = true := by decide +kernel
private theorem sums88 : ∀ i : Fin 8, additionAt (88+i.val) = true := by decide +kernel
private theorem sumChecked (i : ℕ) (hi : i < 96) : additionAt i = true := by
  by_cases h0 : i < 8
  · simpa only [show 0+(i-0)=i by omega] using sums0 ⟨i-0,by omega⟩
  by_cases h8 : i < 16
  · simpa only [show 8+(i-8)=i by omega] using sums8 ⟨i-8,by omega⟩
  by_cases h16 : i < 24
  · simpa only [show 16+(i-16)=i by omega] using sums16 ⟨i-16,by omega⟩
  by_cases h24 : i < 32
  · simpa only [show 24+(i-24)=i by omega] using sums24 ⟨i-24,by omega⟩
  by_cases h32 : i < 40
  · simpa only [show 32+(i-32)=i by omega] using sums32 ⟨i-32,by omega⟩
  by_cases h40 : i < 48
  · simpa only [show 40+(i-40)=i by omega] using sums40 ⟨i-40,by omega⟩
  by_cases h48 : i < 56
  · simpa only [show 48+(i-48)=i by omega] using sums48 ⟨i-48,by omega⟩
  by_cases h56 : i < 64
  · simpa only [show 56+(i-56)=i by omega] using sums56 ⟨i-56,by omega⟩
  by_cases h64 : i < 72
  · simpa only [show 64+(i-64)=i by omega] using sums64 ⟨i-64,by omega⟩
  by_cases h72 : i < 80
  · simpa only [show 72+(i-72)=i by omega] using sums72 ⟨i-72,by omega⟩
  by_cases h80 : i < 88
  · simpa only [show 80+(i-80)=i by omega] using sums80 ⟨i-80,by omega⟩
  by_cases h88 : i < 96
  · simpa only [show 88+(i-88)=i by omega] using sums88 ⟨i-88,by omega⟩
  omega
private theorem zeroChecked : matchesGate (sumRegister 0) (.constant 0) = true := by decide +kernel
private theorem productChecked : matchesGate 94837 (.mul 2 (sumRegister 96)) = true := by decide +kernel
private theorem gammaChecked : matchesGate 94838 (.neg 5) = true := by decide +kernel
private theorem outputChecked : matchesGate sectorOutput (.add 94837 94838) = true := by decide +kernel

private theorem sumChain (V : ℕ → ℝ)
    (h0 : V (sumRegister 0) = 0)
    (ha : ∀ i < 96, V (sumRegister (i+1)) = V (sumRegister i)+V (nodeRegister i)) :
    V (sumRegister 96) = ∑ i : Fin 96,V (nodeRegister i) := by
  have hr (n : ℕ) (hn : n ≤ 96) : V (sumRegister n) = ∑ i ∈ range n,V (nodeRegister i) := by
    induction n with
    | zero => simpa only [sum_range_zero] using h0
    | succ n ih => rw [ha n (by omega),ih (by omega),sum_range_succ]
  rw [Fin.sum_univ_eq_sum_range (fun k => V (nodeRegister k)) 96]
  exact hr 96 le_rfl

private theorem aggregate (V v : ℕ → ℝ)
    (h0 : V (sumRegister 0) = 0)
    (ha : ∀ i < 96, V (sumRegister (i+1)) = V (sumRegister i)+V (nodeRegister i))
    (hmul : V 94837 = V 2*V (sumRegister 96)) (hneg : V 94838 = -(V 5))
    (hout : V sectorOutput = V 94837+V 94838) (hw : V 2=v 2) (hg : V 5=v 5) :
    V sectorOutput = v 2*(∑ i : Fin 96,V (nodeRegister i))-v 5 := by
  rw [hout,hmul,hneg,hw,hg,sumChain V h0 ha,sub_eq_add_neg]

private theorem zeroEval (V : ℕ → ℝ) : (Instruction.constant 0).toExpression.eval V = 0 := by
  simp [Instruction.toExpression,Smale7.Expression.eval]

private theorem aggregateGates (V v : ℕ → ℝ)
    (h : ∀ (i : ℕ) (s : Instruction), matchesGate i s = true → V i = s.toExpression.eval V)
    (hw : V 2 = v 2) (hg : V 5 = v 5) :
    V sectorOutput = v 2*(∑ i : Fin 96,V (nodeRegister i))-v 5 :=
  aggregate V v ((h _ (.constant 0) zeroChecked).trans (zeroEval V))
    (fun i hi => h _ (.add (sumRegister i) (nodeRegister i)) (sumChecked i hi))
    (h _ (.mul 2 (sumRegister 96)) productChecked) (h _ (.neg 5) gammaChecked)
    (h _ (.add 94837 94838) outputChecked) hw hg

theorem sectorOutput_eq_sum (v : ℕ → ℝ) :
    runReal sectorProgram 2541 v sectorOutput =
      v 2*(∑ i : Fin 96,runReal sectorProgram 2541 v (nodeRegister i))-v 5 :=
  aggregateGates (runReal sectorProgram 2541 v) v (fun i s h => gateValue (i:=i) (s:=s) h v)
    (runReal_preserves_inputs sectorProgram 2541 v (k:=2) (by decide))
    (runReal_preserves_inputs sectorProgram 2541 v (k:=5) (by decide))
end Smale7.C07
