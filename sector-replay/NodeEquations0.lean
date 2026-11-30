/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term69 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (v 7)
private theorem gate69 : checkedNodeGate 69 (.neg 7) = true := by decide +kernel
theorem term69_correct (V : ℕ → ℝ) (h : NodeEquations V) : term69 realArithmetic V = V 69 := by
  rw [term69]
  exact (h 69 (.neg 7) gate69).symm
def term70 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 8) (term69 A v)
private theorem gate70 : checkedNodeGate 70 (.add 8 69) = true := by decide +kernel
theorem term70_correct (V : ℕ → ℝ) (h : NodeEquations V) : term70 realArithmetic V = V 70 := by
  rw [term70,term69_correct V h]
  exact (h 70 (.add 8 69) gate70).symm
def term71 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 21) (term70 A v)
private theorem gate71 : checkedNodeGate 71 (.mul 21 70) = true := by decide +kernel
theorem term71_correct (V : ℕ → ℝ) (h : NodeEquations V) : term71 realArithmetic V = V 71 := by
  rw [term71,term70_correct V h]
  exact (h 71 (.mul 21 70) gate71).symm
def term72 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term71 A v) (v 20)
private theorem gate72 : checkedNodeGate 72 (.add 71 20) = true := by decide +kernel
theorem term72_correct (V : ℕ → ℝ) (h : NodeEquations V) : term72 realArithmetic V = V 72 := by
  rw [term72,term71_correct V h]
  exact (h 72 (.add 71 20) gate72).symm
def term73 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term72 A v) (term70 A v)
private theorem gate73 : checkedNodeGate 73 (.mul 72 70) = true := by decide +kernel
theorem term73_correct (V : ℕ → ℝ) (h : NodeEquations V) : term73 realArithmetic V = V 73 := by
  rw [term73,term72_correct V h,term70_correct V h]
  exact (h 73 (.mul 72 70) gate73).symm
def term74 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term73 A v) (v 19)
private theorem gate74 : checkedNodeGate 74 (.add 73 19) = true := by decide +kernel
theorem term74_correct (V : ℕ → ℝ) (h : NodeEquations V) : term74 realArithmetic V = V 74 := by
  rw [term74,term73_correct V h]
  exact (h 74 (.add 73 19) gate74).symm
def term75 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term74 A v) (term70 A v)
private theorem gate75 : checkedNodeGate 75 (.mul 74 70) = true := by decide +kernel
theorem term75_correct (V : ℕ → ℝ) (h : NodeEquations V) : term75 realArithmetic V = V 75 := by
  rw [term75,term74_correct V h,term70_correct V h]
  exact (h 75 (.mul 74 70) gate75).symm
def term76 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term75 A v) (v 18)
private theorem gate76 : checkedNodeGate 76 (.add 75 18) = true := by decide +kernel
theorem term76_correct (V : ℕ → ℝ) (h : NodeEquations V) : term76 realArithmetic V = V 76 := by
  rw [term76,term75_correct V h]
  exact (h 76 (.add 75 18) gate76).symm
def term77 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term76 A v) (term70 A v)
private theorem gate77 : checkedNodeGate 77 (.mul 76 70) = true := by decide +kernel
theorem term77_correct (V : ℕ → ℝ) (h : NodeEquations V) : term77 realArithmetic V = V 77 := by
  rw [term77,term76_correct V h,term70_correct V h]
  exact (h 77 (.mul 76 70) gate77).symm
def term78 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term77 A v) (v 17)
private theorem gate78 : checkedNodeGate 78 (.add 77 17) = true := by decide +kernel
theorem term78_correct (V : ℕ → ℝ) (h : NodeEquations V) : term78 realArithmetic V = V 78 := by
  rw [term78,term77_correct V h]
  exact (h 78 (.add 77 17) gate78).symm
def term79 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term78 A v) (term70 A v)
private theorem gate79 : checkedNodeGate 79 (.mul 78 70) = true := by decide +kernel
theorem term79_correct (V : ℕ → ℝ) (h : NodeEquations V) : term79 realArithmetic V = V 79 := by
  rw [term79,term78_correct V h,term70_correct V h]
  exact (h 79 (.mul 78 70) gate79).symm
def term80 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term79 A v) (v 16)
private theorem gate80 : checkedNodeGate 80 (.add 79 16) = true := by decide +kernel
theorem term80_correct (V : ℕ → ℝ) (h : NodeEquations V) : term80 realArithmetic V = V 80 := by
  rw [term80,term79_correct V h]
  exact (h 80 (.add 79 16) gate80).symm
def term81 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term80 A v) (term70 A v)
private theorem gate81 : checkedNodeGate 81 (.mul 80 70) = true := by decide +kernel
theorem term81_correct (V : ℕ → ℝ) (h : NodeEquations V) : term81 realArithmetic V = V 81 := by
  rw [term81,term80_correct V h,term70_correct V h]
  exact (h 81 (.mul 80 70) gate81).symm
def term82 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term81 A v) (v 15)
private theorem gate82 : checkedNodeGate 82 (.add 81 15) = true := by decide +kernel
theorem term82_correct (V : ℕ → ℝ) (h : NodeEquations V) : term82 realArithmetic V = V 82 := by
  rw [term82,term81_correct V h]
  exact (h 82 (.add 81 15) gate82).symm
def term83 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term82 A v) (term70 A v)
private theorem gate83 : checkedNodeGate 83 (.mul 82 70) = true := by decide +kernel
theorem term83_correct (V : ℕ → ℝ) (h : NodeEquations V) : term83 realArithmetic V = V 83 := by
  rw [term83,term82_correct V h,term70_correct V h]
  exact (h 83 (.mul 82 70) gate83).symm
def term84 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term83 A v) (v 14)
private theorem gate84 : checkedNodeGate 84 (.add 83 14) = true := by decide +kernel
theorem term84_correct (V : ℕ → ℝ) (h : NodeEquations V) : term84 realArithmetic V = V 84 := by
  rw [term84,term83_correct V h]
  exact (h 84 (.add 83 14) gate84).symm
def term85 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term84 A v) (term70 A v)
private theorem gate85 : checkedNodeGate 85 (.mul 84 70) = true := by decide +kernel
theorem term85_correct (V : ℕ → ℝ) (h : NodeEquations V) : term85 realArithmetic V = V 85 := by
  rw [term85,term84_correct V h,term70_correct V h]
  exact (h 85 (.mul 84 70) gate85).symm
def term86 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term85 A v) (v 13)
private theorem gate86 : checkedNodeGate 86 (.add 85 13) = true := by decide +kernel
theorem term86_correct (V : ℕ → ℝ) (h : NodeEquations V) : term86 realArithmetic V = V 86 := by
  rw [term86,term85_correct V h]
  exact (h 86 (.add 85 13) gate86).symm
def term87 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term86 A v) (term70 A v)
private theorem gate87 : checkedNodeGate 87 (.mul 86 70) = true := by decide +kernel
theorem term87_correct (V : ℕ → ℝ) (h : NodeEquations V) : term87 realArithmetic V = V 87 := by
  rw [term87,term86_correct V h,term70_correct V h]
  exact (h 87 (.mul 86 70) gate87).symm
def term88 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term87 A v) (v 12)
private theorem gate88 : checkedNodeGate 88 (.add 87 12) = true := by decide +kernel
theorem term88_correct (V : ℕ → ℝ) (h : NodeEquations V) : term88 realArithmetic V = V 88 := by
  rw [term88,term87_correct V h]
  exact (h 88 (.add 87 12) gate88).symm
def term89 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term88 A v) (term70 A v)
private theorem gate89 : checkedNodeGate 89 (.mul 88 70) = true := by decide +kernel
theorem term89_correct (V : ℕ → ℝ) (h : NodeEquations V) : term89 realArithmetic V = V 89 := by
  rw [term89,term88_correct V h,term70_correct V h]
  exact (h 89 (.mul 88 70) gate89).symm
def term90 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term89 A v) (v 11)
private theorem gate90 : checkedNodeGate 90 (.add 89 11) = true := by decide +kernel
theorem term90_correct (V : ℕ → ℝ) (h : NodeEquations V) : term90 realArithmetic V = V 90 := by
  rw [term90,term89_correct V h]
  exact (h 90 (.add 89 11) gate90).symm
def term91 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term90 A v) (term70 A v)
private theorem gate91 : checkedNodeGate 91 (.mul 90 70) = true := by decide +kernel
theorem term91_correct (V : ℕ → ℝ) (h : NodeEquations V) : term91 realArithmetic V = V 91 := by
  rw [term91,term90_correct V h,term70_correct V h]
  exact (h 91 (.mul 90 70) gate91).symm
def term92 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term91 A v) (v 10)
private theorem gate92 : checkedNodeGate 92 (.add 91 10) = true := by decide +kernel
theorem term92_correct (V : ℕ → ℝ) (h : NodeEquations V) : term92 realArithmetic V = V 92 := by
  rw [term92,term91_correct V h]
  exact (h 92 (.add 91 10) gate92).symm
def term93 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term92 A v) (term70 A v)
private theorem gate93 : checkedNodeGate 93 (.mul 92 70) = true := by decide +kernel
theorem term93_correct (V : ℕ → ℝ) (h : NodeEquations V) : term93 realArithmetic V = V 93 := by
  rw [term93,term92_correct V h,term70_correct V h]
  exact (h 93 (.mul 92 70) gate93).symm
def term94 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term93 A v) (v 9)
private theorem gate94 : checkedNodeGate 94 (.add 93 9) = true := by decide +kernel
theorem term94_correct (V : ℕ → ℝ) (h : NodeEquations V) : term94 realArithmetic V = V 94 := by
  rw [term94,term93_correct V h]
  exact (h 94 (.add 93 9) gate94).symm
def term95 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1
private theorem gate95 : checkedNodeGate 95 (.constant (1:ℚ)) = true := by decide +kernel
theorem term95_correct (V : ℕ → ℝ) (h : NodeEquations V) : term95 realArithmetic V = V 95 := by
  rw [term95]
  have hh := h 95 (.constant (1:ℚ)) gate95
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term96 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term94 A v) (term94 A v)
private theorem gate96 : checkedNodeGate 96 (.mul 94 94) = true := by decide +kernel
theorem term96_correct (V : ℕ → ℝ) (h : NodeEquations V) : term96 realArithmetic V = V 96 := by
  rw [term96,term94_correct V h]
  exact (h 96 (.mul 94 94) gate96).symm
def term97 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term96 A v)
private theorem gate97 : checkedNodeGate 97 (.mul 95 96) = true := by decide +kernel
theorem term97_correct (V : ℕ → ℝ) (h : NodeEquations V) : term97 realArithmetic V = V 97 := by
  rw [term97,term95_correct V h,term96_correct V h]
  exact (h 97 (.mul 95 96) gate97).symm
def term98 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 30) (term97 A v)
private theorem gate98 : checkedNodeGate 98 (.mul 30 97) = true := by decide +kernel
theorem term98_correct (V : ℕ → ℝ) (h : NodeEquations V) : term98 realArithmetic V = V 98 := by
  rw [term98,term97_correct V h]
  exact (h 98 (.mul 30 97) gate98).symm
def term99 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term98 A v) (v 29)
private theorem gate99 : checkedNodeGate 99 (.add 98 29) = true := by decide +kernel
theorem term99_correct (V : ℕ → ℝ) (h : NodeEquations V) : term99 realArithmetic V = V 99 := by
  rw [term99,term98_correct V h]
  exact (h 99 (.add 98 29) gate99).symm
def term100 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term99 A v) (term97 A v)
private theorem gate100 : checkedNodeGate 100 (.mul 99 97) = true := by decide +kernel
theorem term100_correct (V : ℕ → ℝ) (h : NodeEquations V) : term100 realArithmetic V = V 100 := by
  rw [term100,term99_correct V h,term97_correct V h]
  exact (h 100 (.mul 99 97) gate100).symm
def term101 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term100 A v) (v 28)
private theorem gate101 : checkedNodeGate 101 (.add 100 28) = true := by decide +kernel
theorem term101_correct (V : ℕ → ℝ) (h : NodeEquations V) : term101 realArithmetic V = V 101 := by
  rw [term101,term100_correct V h]
  exact (h 101 (.add 100 28) gate101).symm
def term102 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term101 A v) (term97 A v)
private theorem gate102 : checkedNodeGate 102 (.mul 101 97) = true := by decide +kernel
theorem term102_correct (V : ℕ → ℝ) (h : NodeEquations V) : term102 realArithmetic V = V 102 := by
  rw [term102,term101_correct V h,term97_correct V h]
  exact (h 102 (.mul 101 97) gate102).symm
def term103 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term102 A v) (v 27)
private theorem gate103 : checkedNodeGate 103 (.add 102 27) = true := by decide +kernel
theorem term103_correct (V : ℕ → ℝ) (h : NodeEquations V) : term103 realArithmetic V = V 103 := by
  rw [term103,term102_correct V h]
  exact (h 103 (.add 102 27) gate103).symm
def term104 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term103 A v) (term97 A v)
private theorem gate104 : checkedNodeGate 104 (.mul 103 97) = true := by decide +kernel
theorem term104_correct (V : ℕ → ℝ) (h : NodeEquations V) : term104 realArithmetic V = V 104 := by
  rw [term104,term103_correct V h,term97_correct V h]
  exact (h 104 (.mul 103 97) gate104).symm
def term105 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term104 A v) (v 26)
private theorem gate105 : checkedNodeGate 105 (.add 104 26) = true := by decide +kernel
theorem term105_correct (V : ℕ → ℝ) (h : NodeEquations V) : term105 realArithmetic V = V 105 := by
  rw [term105,term104_correct V h]
  exact (h 105 (.add 104 26) gate105).symm
def term106 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term105 A v) (term97 A v)
private theorem gate106 : checkedNodeGate 106 (.mul 105 97) = true := by decide +kernel
theorem term106_correct (V : ℕ → ℝ) (h : NodeEquations V) : term106 realArithmetic V = V 106 := by
  rw [term106,term105_correct V h,term97_correct V h]
  exact (h 106 (.mul 105 97) gate106).symm
def term107 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term106 A v) (v 25)
private theorem gate107 : checkedNodeGate 107 (.add 106 25) = true := by decide +kernel
theorem term107_correct (V : ℕ → ℝ) (h : NodeEquations V) : term107 realArithmetic V = V 107 := by
  rw [term107,term106_correct V h]
  exact (h 107 (.add 106 25) gate107).symm
def term108 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term107 A v) (term97 A v)
private theorem gate108 : checkedNodeGate 108 (.mul 107 97) = true := by decide +kernel
theorem term108_correct (V : ℕ → ℝ) (h : NodeEquations V) : term108 realArithmetic V = V 108 := by
  rw [term108,term107_correct V h,term97_correct V h]
  exact (h 108 (.mul 107 97) gate108).symm
def term109 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term108 A v) (v 24)
private theorem gate109 : checkedNodeGate 109 (.add 108 24) = true := by decide +kernel
theorem term109_correct (V : ℕ → ℝ) (h : NodeEquations V) : term109 realArithmetic V = V 109 := by
  rw [term109,term108_correct V h]
  exact (h 109 (.add 108 24) gate109).symm
def term110 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term109 A v) (term97 A v)
private theorem gate110 : checkedNodeGate 110 (.mul 109 97) = true := by decide +kernel
theorem term110_correct (V : ℕ → ℝ) (h : NodeEquations V) : term110 realArithmetic V = V 110 := by
  rw [term110,term109_correct V h,term97_correct V h]
  exact (h 110 (.mul 109 97) gate110).symm
def term111 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term110 A v) (v 23)
private theorem gate111 : checkedNodeGate 111 (.add 110 23) = true := by decide +kernel
theorem term111_correct (V : ℕ → ℝ) (h : NodeEquations V) : term111 realArithmetic V = V 111 := by
  rw [term111,term110_correct V h]
  exact (h 111 (.add 110 23) gate111).symm
def term112 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term111 A v) (term97 A v)
private theorem gate112 : checkedNodeGate 112 (.mul 111 97) = true := by decide +kernel
theorem term112_correct (V : ℕ → ℝ) (h : NodeEquations V) : term112 realArithmetic V = V 112 := by
  rw [term112,term111_correct V h,term97_correct V h]
  exact (h 112 (.mul 111 97) gate112).symm
def term113 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term112 A v) (v 22)
private theorem gate113 : checkedNodeGate 113 (.add 112 22) = true := by decide +kernel
theorem term113_correct (V : ℕ → ℝ) (h : NodeEquations V) : term113 realArithmetic V = V 113 := by
  rw [term113,term112_correct V h]
  exact (h 113 (.add 112 22) gate113).symm
def term114 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term94 A v) (term113 A v)
private theorem gate114 : checkedNodeGate 114 (.mul 94 113) = true := by decide +kernel
theorem term114_correct (V : ℕ → ℝ) (h : NodeEquations V) : term114 realArithmetic V = V 114 := by
  rw [term114,term94_correct V h,term113_correct V h]
  exact (h 114 (.mul 94 113) gate114).symm
def term115 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 0
private theorem gate115 : checkedNodeGate 115 (.constant (0:ℚ)) = true := by decide +kernel
theorem term115_correct (V : ℕ → ℝ) (h : NodeEquations V) : term115 realArithmetic V = V 115 := by
  rw [term115]
  have hh := h 115 (.constant (0:ℚ)) gate115
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term116 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 2) (v 43)
private theorem gate116 : checkedNodeGate 116 (.mul 2 43) = true := by decide +kernel
theorem term116_correct (V : ℕ → ℝ) (h : NodeEquations V) : term116 realArithmetic V = V 116 := by
  rw [term116]
  exact (h 116 (.mul 2 43) gate116).symm
def term117 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 1) (term116 A v)
private theorem gate117 : checkedNodeGate 117 (.add 1 116) = true := by decide +kernel
theorem term117_correct (V : ℕ → ℝ) (h : NodeEquations V) : term117 realArithmetic V = V 117 := by
  rw [term117,term116_correct V h]
  exact (h 117 (.add 1 116) gate117).symm
def term118 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.cos (term117 A v)
private theorem gate118 : checkedNodeGate 118 (.cos 117) = true := by decide +kernel
theorem term118_correct (V : ℕ → ℝ) (h : NodeEquations V) : term118 realArithmetic V = V 118 := by
  rw [term118,term117_correct V h]
  exact (h 118 (.cos 117) gate118).symm
def term119 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.sin (term117 A v)
private theorem gate119 : checkedNodeGate 119 (.sin 117) = true := by decide +kernel
theorem term119_correct (V : ℕ → ℝ) (h : NodeEquations V) : term119 realArithmetic V = V 119 := by
  rw [term119,term117_correct V h]
  exact (h 119 (.sin 117) gate119).symm
def term120 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term118 A v)
private theorem gate120 : checkedNodeGate 120 (.inv 118) = true := by decide +kernel
theorem term120_correct (V : ℕ → ℝ) (h : NodeEquations V) : term120 realArithmetic V = V 120 := by
  rw [term120,term118_correct V h]
  exact (h 120 (.inv 118) gate120).symm
def term121 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term119 A v) (term120 A v)
private theorem gate121 : checkedNodeGate 121 (.mul 119 120) = true := by decide +kernel
theorem term121_correct (V : ℕ → ℝ) (h : NodeEquations V) : term121 realArithmetic V = V 121 := by
  rw [term121,term119_correct V h,term120_correct V h]
  exact (h 121 (.mul 119 120) gate121).symm
def term122 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 0) (term120 A v)
private theorem gate122 : checkedNodeGate 122 (.mul 0 120) = true := by decide +kernel
theorem term122_correct (V : ℕ → ℝ) (h : NodeEquations V) : term122 realArithmetic V = V 122 := by
  rw [term122,term120_correct V h]
  exact (h 122 (.mul 0 120) gate122).symm
def term123 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term122 A v) (term122 A v)
private theorem gate123 : checkedNodeGate 123 (.mul 122 122) = true := by decide +kernel
theorem term123_correct (V : ℕ → ℝ) (h : NodeEquations V) : term123 realArithmetic V = V 123 := by
  rw [term123,term122_correct V h]
  exact (h 123 (.mul 122 122) gate123).symm
def term124 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term123 A v)
private theorem gate124 : checkedNodeGate 124 (.mul 95 123) = true := by decide +kernel
theorem term124_correct (V : ℕ → ℝ) (h : NodeEquations V) : term124 realArithmetic V = V 124 := by
  rw [term124,term95_correct V h,term123_correct V h]
  exact (h 124 (.mul 95 123) gate124).symm
def term125 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.log (term124 A v)
private theorem gate125 : checkedNodeGate 125 (.log 124) = true := by decide +kernel
theorem term125_correct (V : ℕ → ℝ) (h : NodeEquations V) : term125 realArithmetic V = V 125 := by
  rw [term125,term124_correct V h]
  exact (h 125 (.log 124) gate125).symm
def term126 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2
private theorem gate126 : checkedNodeGate 126 (.constant (2:ℚ)) = true := by decide +kernel
theorem term126_correct (V : ℕ → ℝ) (h : NodeEquations V) : term126 realArithmetic V = V 126 := by
  rw [term126]
  have hh := h 126 (.constant (2:ℚ)) gate126
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term127 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term126 A v)
private theorem gate127 : checkedNodeGate 127 (.inv 126) = true := by decide +kernel
theorem term127_correct (V : ℕ → ℝ) (h : NodeEquations V) : term127 realArithmetic V = V 127 := by
  rw [term127,term126_correct V h]
  exact (h 127 (.inv 126) gate127).symm
def term128 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term125 A v) (term127 A v)
private theorem gate128 : checkedNodeGate 128 (.mul 125 127) = true := by decide +kernel
theorem term128_correct (V : ℕ → ℝ) (h : NodeEquations V) : term128 realArithmetic V = V 128 := by
  rw [term128,term125_correct V h,term127_correct V h]
  exact (h 128 (.mul 125 127) gate128).symm
def term129 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term124 A v) (term69 A v)
private theorem gate129 : checkedNodeGate 129 (.add 124 69) = true := by decide +kernel
theorem term129_correct (V : ℕ → ℝ) (h : NodeEquations V) : term129 realArithmetic V = V 129 := by
  rw [term129,term124_correct V h,term69_correct V h]
  exact (h 129 (.add 124 69) gate129).symm
def term130 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 21) (term129 A v)
private theorem gate130 : checkedNodeGate 130 (.mul 21 129) = true := by decide +kernel
theorem term130_correct (V : ℕ → ℝ) (h : NodeEquations V) : term130 realArithmetic V = V 130 := by
  rw [term130,term129_correct V h]
  exact (h 130 (.mul 21 129) gate130).symm
def term131 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term130 A v) (v 20)
private theorem gate131 : checkedNodeGate 131 (.add 130 20) = true := by decide +kernel
theorem term131_correct (V : ℕ → ℝ) (h : NodeEquations V) : term131 realArithmetic V = V 131 := by
  rw [term131,term130_correct V h]
  exact (h 131 (.add 130 20) gate131).symm
def term132 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term131 A v) (term129 A v)
private theorem gate132 : checkedNodeGate 132 (.mul 131 129) = true := by decide +kernel
theorem term132_correct (V : ℕ → ℝ) (h : NodeEquations V) : term132 realArithmetic V = V 132 := by
  rw [term132,term131_correct V h,term129_correct V h]
  exact (h 132 (.mul 131 129) gate132).symm
end Smale7.C07
