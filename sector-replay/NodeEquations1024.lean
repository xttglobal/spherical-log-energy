/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations960
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term1093 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1092 A v) (term937 A v)
private theorem gate1093 : checkedNodeGate 1093 (.mul 1092 937) = true := by decide +kernel
theorem term1093_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1093 realArithmetic V = V 1093 := by
  rw [term1093,term1092_correct V h,term937_correct V h]
  exact (h 1093 (.mul 1092 937) gate1093).symm
def term1094 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1086 A v) (term1093 A v)
private theorem gate1094 : checkedNodeGate 1094 (.add 1086 1093) = true := by decide +kernel
theorem term1094_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1094 realArithmetic V = V 1094 := by
  rw [term1094,term1086_correct V h,term1093_correct V h]
  exact (h 1094 (.add 1086 1093) gate1094).symm
def term1095 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3168
private theorem gate1095 : checkedNodeGate 1095 (.constant (3168:ℚ)) = true := by decide +kernel
theorem term1095_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1095 realArithmetic V = V 1095 := by
  rw [term1095]
  have hh := h 1095 (.constant (3168:ℚ)) gate1095
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1096 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1095 A v)
private theorem gate1096 : checkedNodeGate 1096 (.mul 435 1095) = true := by decide +kernel
theorem term1096_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1096 realArithmetic V = V 1096 := by
  rw [term1096,term435_correct V h,term1095_correct V h]
  exact (h 1096 (.mul 435 1095) gate1096).symm
def term1097 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1096 A v) (term387 A v)
private theorem gate1097 : checkedNodeGate 1097 (.mul 1096 387) = true := by decide +kernel
theorem term1097_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1097 realArithmetic V = V 1097 := by
  rw [term1097,term1096_correct V h,term387_correct V h]
  exact (h 1097 (.mul 1096 387) gate1097).symm
def term1098 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term391 A v)
private theorem gate1098 : checkedNodeGate 1098 (.mul 439 391) = true := by decide +kernel
theorem term1098_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1098 realArithmetic V = V 1098 := by
  rw [term1098,term439_correct V h,term391_correct V h]
  exact (h 1098 (.mul 439 391) gate1098).symm
def term1099 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1097 A v) (term1098 A v)
private theorem gate1099 : checkedNodeGate 1099 (.add 1097 1098) = true := by decide +kernel
theorem term1099_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1099 realArithmetic V = V 1099 := by
  rw [term1099,term1097_correct V h,term1098_correct V h]
  exact (h 1099 (.add 1097 1098) gate1099).symm
def term1100 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1099 A v) (term126 A v)
private theorem gate1100 : checkedNodeGate 1100 (.mul 1099 126) = true := by decide +kernel
theorem term1100_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1100 realArithmetic V = V 1100 := by
  rw [term1100,term1099_correct V h,term126_correct V h]
  exact (h 1100 (.mul 1099 126) gate1100).symm
def term1101 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1100 A v) (term1017 A v)
private theorem gate1101 : checkedNodeGate 1101 (.mul 1100 1017) = true := by decide +kernel
theorem term1101_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1101 realArithmetic V = V 1101 := by
  rw [term1101,term1100_correct V h,term1017_correct V h]
  exact (h 1101 (.mul 1100 1017) gate1101).symm
def term1102 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1094 A v) (term1101 A v)
private theorem gate1102 : checkedNodeGate 1102 (.add 1094 1101) = true := by decide +kernel
theorem term1102_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1102 realArithmetic V = V 1102 := by
  rw [term1102,term1094_correct V h,term1101_correct V h]
  exact (h 1102 (.add 1094 1101) gate1102).symm
def term1103 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3564
private theorem gate1103 : checkedNodeGate 1103 (.constant (3564:ℚ)) = true := by decide +kernel
theorem term1103_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1103 realArithmetic V = V 1103 := by
  rw [term1103]
  have hh := h 1103 (.constant (3564:ℚ)) gate1103
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1104 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1103 A v)
private theorem gate1104 : checkedNodeGate 1104 (.mul 435 1103) = true := by decide +kernel
theorem term1104_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1104 realArithmetic V = V 1104 := by
  rw [term1104,term435_correct V h,term1103_correct V h]
  exact (h 1104 (.mul 435 1103) gate1104).symm
def term1105 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1104 A v) (term403 A v)
private theorem gate1105 : checkedNodeGate 1105 (.mul 1104 403) = true := by decide +kernel
theorem term1105_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1105 realArithmetic V = V 1105 := by
  rw [term1105,term1104_correct V h,term403_correct V h]
  exact (h 1105 (.mul 1104 403) gate1105).symm
def term1106 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term407 A v)
private theorem gate1106 : checkedNodeGate 1106 (.mul 439 407) = true := by decide +kernel
theorem term1106_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1106 realArithmetic V = V 1106 := by
  rw [term1106,term439_correct V h,term407_correct V h]
  exact (h 1106 (.mul 439 407) gate1106).symm
def term1107 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1105 A v) (term1106 A v)
private theorem gate1107 : checkedNodeGate 1107 (.add 1105 1106) = true := by decide +kernel
theorem term1107_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1107 realArithmetic V = V 1107 := by
  rw [term1107,term1105_correct V h,term1106_correct V h]
  exact (h 1107 (.add 1105 1106) gate1107).symm
def term1108 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1107 A v) (term126 A v)
private theorem gate1108 : checkedNodeGate 1108 (.mul 1107 126) = true := by decide +kernel
theorem term1108_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1108 realArithmetic V = V 1108 := by
  rw [term1108,term1107_correct V h,term126_correct V h]
  exact (h 1108 (.mul 1107 126) gate1108).symm
def term1109 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1108 A v) (term1026 A v)
private theorem gate1109 : checkedNodeGate 1109 (.mul 1108 1026) = true := by decide +kernel
theorem term1109_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1109 realArithmetic V = V 1109 := by
  rw [term1109,term1108_correct V h,term1026_correct V h]
  exact (h 1109 (.mul 1108 1026) gate1109).symm
def term1110 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1102 A v) (term1109 A v)
private theorem gate1110 : checkedNodeGate 1110 (.add 1102 1109) = true := by decide +kernel
theorem term1110_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1110 realArithmetic V = V 1110 := by
  rw [term1110,term1102_correct V h,term1109_correct V h]
  exact (h 1110 (.add 1102 1109) gate1110).symm
def term1111 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3960
private theorem gate1111 : checkedNodeGate 1111 (.constant (3960:ℚ)) = true := by decide +kernel
theorem term1111_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1111 realArithmetic V = V 1111 := by
  rw [term1111]
  have hh := h 1111 (.constant (3960:ℚ)) gate1111
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1112 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1111 A v)
private theorem gate1112 : checkedNodeGate 1112 (.mul 435 1111) = true := by decide +kernel
theorem term1112_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1112 realArithmetic V = V 1112 := by
  rw [term1112,term435_correct V h,term1111_correct V h]
  exact (h 1112 (.mul 435 1111) gate1112).symm
def term1113 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1112 A v) (term419 A v)
private theorem gate1113 : checkedNodeGate 1113 (.mul 1112 419) = true := by decide +kernel
theorem term1113_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1113 realArithmetic V = V 1113 := by
  rw [term1113,term1112_correct V h,term419_correct V h]
  exact (h 1113 (.mul 1112 419) gate1113).symm
def term1114 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term423 A v)
private theorem gate1114 : checkedNodeGate 1114 (.mul 439 423) = true := by decide +kernel
theorem term1114_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1114 realArithmetic V = V 1114 := by
  rw [term1114,term439_correct V h,term423_correct V h]
  exact (h 1114 (.mul 439 423) gate1114).symm
def term1115 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1113 A v) (term1114 A v)
private theorem gate1115 : checkedNodeGate 1115 (.add 1113 1114) = true := by decide +kernel
theorem term1115_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1115 realArithmetic V = V 1115 := by
  rw [term1115,term1113_correct V h,term1114_correct V h]
  exact (h 1115 (.add 1113 1114) gate1115).symm
def term1116 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1115 A v) (term126 A v)
private theorem gate1116 : checkedNodeGate 1116 (.mul 1115 126) = true := by decide +kernel
theorem term1116_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1116 realArithmetic V = V 1116 := by
  rw [term1116,term1115_correct V h,term126_correct V h]
  exact (h 1116 (.mul 1115 126) gate1116).symm
def term1117 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 126
private theorem gate1117 : checkedNodeGate 1117 (.constant (126:ℚ)) = true := by decide +kernel
theorem term1117_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1117 realArithmetic V = V 1117 := by
  rw [term1117]
  have hh := h 1117 (.constant (126:ℚ)) gate1117
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1118 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term1117 A v)
private theorem gate1118 : checkedNodeGate 1118 (.inv 1117) = true := by decide +kernel
theorem term1118_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1118 realArithmetic V = V 1118 := by
  rw [term1118,term1117_correct V h]
  exact (h 1118 (.inv 1117) gate1118).symm
def term1119 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1116 A v) (term1118 A v)
private theorem gate1119 : checkedNodeGate 1119 (.mul 1116 1118) = true := by decide +kernel
theorem term1119_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1119 realArithmetic V = V 1119 := by
  rw [term1119,term1116_correct V h,term1118_correct V h]
  exact (h 1119 (.mul 1116 1118) gate1119).symm
def term1120 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1110 A v) (term1119 A v)
private theorem gate1120 : checkedNodeGate 1120 (.add 1110 1119) = true := by decide +kernel
theorem term1120_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1120 realArithmetic V = V 1120 := by
  rw [term1120,term1110_correct V h,term1119_correct V h]
  exact (h 1120 (.add 1110 1119) gate1120).symm
def term1121 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 4356
private theorem gate1121 : checkedNodeGate 1121 (.constant (4356:ℚ)) = true := by decide +kernel
theorem term1121_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1121 realArithmetic V = V 1121 := by
  rw [term1121]
  have hh := h 1121 (.constant (4356:ℚ)) gate1121
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1122 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1121 A v)
private theorem gate1122 : checkedNodeGate 1122 (.mul 435 1121) = true := by decide +kernel
theorem term1122_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1122 realArithmetic V = V 1122 := by
  rw [term1122,term435_correct V h,term1121_correct V h]
  exact (h 1122 (.mul 435 1121) gate1122).symm
def term1123 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1122 A v) (term435 A v)
private theorem gate1123 : checkedNodeGate 1123 (.mul 1122 435) = true := by decide +kernel
theorem term1123_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1123 realArithmetic V = V 1123 := by
  rw [term1123,term1122_correct V h,term435_correct V h]
  exact (h 1123 (.mul 1122 435) gate1123).symm
def term1124 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term439 A v)
private theorem gate1124 : checkedNodeGate 1124 (.mul 439 439) = true := by decide +kernel
theorem term1124_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1124 realArithmetic V = V 1124 := by
  rw [term1124,term439_correct V h]
  exact (h 1124 (.mul 439 439) gate1124).symm
def term1125 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1123 A v) (term1124 A v)
private theorem gate1125 : checkedNodeGate 1125 (.add 1123 1124) = true := by decide +kernel
theorem term1125_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1125 realArithmetic V = V 1125 := by
  rw [term1125,term1123_correct V h,term1124_correct V h]
  exact (h 1125 (.add 1123 1124) gate1125).symm
def term1126 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1125 A v) (term95 A v)
private theorem gate1126 : checkedNodeGate 1126 (.mul 1125 95) = true := by decide +kernel
theorem term1126_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1126 realArithmetic V = V 1126 := by
  rw [term1126,term1125_correct V h,term95_correct V h]
  exact (h 1126 (.mul 1125 95) gate1126).symm
def term1127 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term1029 A v)
private theorem gate1127 : checkedNodeGate 1127 (.inv 1029) = true := by decide +kernel
theorem term1127_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1127 realArithmetic V = V 1127 := by
  rw [term1127,term1029_correct V h]
  exact (h 1127 (.inv 1029) gate1127).symm
def term1128 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1126 A v) (term1127 A v)
private theorem gate1128 : checkedNodeGate 1128 (.mul 1126 1127) = true := by decide +kernel
theorem term1128_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1128 realArithmetic V = V 1128 := by
  rw [term1128,term1126_correct V h,term1127_correct V h]
  exact (h 1128 (.mul 1126 1127) gate1128).symm
def term1129 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1120 A v) (term1128 A v)
private theorem gate1129 : checkedNodeGate 1129 (.add 1120 1128) = true := by decide +kernel
theorem term1129_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1129 realArithmetic V = V 1129 := by
  rw [term1129,term1120_correct V h,term1128_correct V h]
  exact (h 1129 (.add 1120 1128) gate1129).symm
def term1130 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term522 A v)
private theorem gate1130 : checkedNodeGate 1130 (.mul 451 522) = true := by decide +kernel
theorem term1130_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1130 realArithmetic V = V 1130 := by
  rw [term1130,term451_correct V h,term522_correct V h]
  exact (h 1130 (.mul 451 522) gate1130).symm
def term1131 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1130 A v) (term467 A v)
private theorem gate1131 : checkedNodeGate 1131 (.mul 1130 467) = true := by decide +kernel
theorem term1131_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1131 realArithmetic V = V 1131 := by
  rw [term1131,term1130_correct V h,term467_correct V h]
  exact (h 1131 (.mul 1130 467) gate1131).symm
def term1132 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term480 A v)
private theorem gate1132 : checkedNodeGate 1132 (.mul 455 480) = true := by decide +kernel
theorem term1132_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1132 realArithmetic V = V 1132 := by
  rw [term1132,term455_correct V h,term480_correct V h]
  exact (h 1132 (.mul 455 480) gate1132).symm
def term1133 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1131 A v) (term1132 A v)
private theorem gate1133 : checkedNodeGate 1133 (.add 1131 1132) = true := by decide +kernel
theorem term1133_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1133 realArithmetic V = V 1133 := by
  rw [term1133,term1131_correct V h,term1132_correct V h]
  exact (h 1133 (.add 1131 1132) gate1133).symm
def term1134 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1133 A v) (term126 A v)
private theorem gate1134 : checkedNodeGate 1134 (.mul 1133 126) = true := by decide +kernel
theorem term1134_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1134 realArithmetic V = V 1134 := by
  rw [term1134,term1133_correct V h,term126_correct V h]
  exact (h 1134 (.mul 1133 126) gate1134).symm
def term1135 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 74
private theorem gate1135 : checkedNodeGate 1135 (.constant (74:ℚ)) = true := by decide +kernel
theorem term1135_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1135 realArithmetic V = V 1135 := by
  rw [term1135]
  have hh := h 1135 (.constant (74:ℚ)) gate1135
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1136 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term1135 A v)
private theorem gate1136 : checkedNodeGate 1136 (.inv 1135) = true := by decide +kernel
theorem term1136_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1136 realArithmetic V = V 1136 := by
  rw [term1136,term1135_correct V h]
  exact (h 1136 (.inv 1135) gate1136).symm
def term1137 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1134 A v) (term1136 A v)
private theorem gate1137 : checkedNodeGate 1137 (.mul 1134 1136) = true := by decide +kernel
theorem term1137_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1137 realArithmetic V = V 1137 := by
  rw [term1137,term1134_correct V h,term1136_correct V h]
  exact (h 1137 (.mul 1134 1136) gate1137).symm
def term1138 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1129 A v) (term1137 A v)
private theorem gate1138 : checkedNodeGate 1138 (.add 1129 1137) = true := by decide +kernel
theorem term1138_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1138 realArithmetic V = V 1138 := by
  rw [term1138,term1129_correct V h,term1137_correct V h]
  exact (h 1138 (.add 1129 1137) gate1138).symm
def term1139 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term590 A v)
private theorem gate1139 : checkedNodeGate 1139 (.mul 451 590) = true := by decide +kernel
theorem term1139_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1139 realArithmetic V = V 1139 := by
  rw [term1139,term451_correct V h,term590_correct V h]
  exact (h 1139 (.mul 451 590) gate1139).symm
def term1140 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1139 A v) (term275 A v)
private theorem gate1140 : checkedNodeGate 1140 (.mul 1139 275) = true := by decide +kernel
theorem term1140_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1140 realArithmetic V = V 1140 := by
  rw [term1140,term1139_correct V h,term275_correct V h]
  exact (h 1140 (.mul 1139 275) gate1140).symm
def term1141 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term279 A v)
private theorem gate1141 : checkedNodeGate 1141 (.mul 455 279) = true := by decide +kernel
theorem term1141_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1141 realArithmetic V = V 1141 := by
  rw [term1141,term455_correct V h,term279_correct V h]
  exact (h 1141 (.mul 455 279) gate1141).symm
def term1142 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1140 A v) (term1141 A v)
private theorem gate1142 : checkedNodeGate 1142 (.add 1140 1141) = true := by decide +kernel
theorem term1142_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1142 realArithmetic V = V 1142 := by
  rw [term1142,term1140_correct V h,term1141_correct V h]
  exact (h 1142 (.add 1140 1141) gate1142).symm
def term1143 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1142 A v) (term126 A v)
private theorem gate1143 : checkedNodeGate 1143 (.mul 1142 126) = true := by decide +kernel
theorem term1143_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1143 realArithmetic V = V 1143 := by
  rw [term1143,term1142_correct V h,term126_correct V h]
  exact (h 1143 (.mul 1142 126) gate1143).symm
def term1144 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1143 A v) (term773 A v)
private theorem gate1144 : checkedNodeGate 1144 (.mul 1143 773) = true := by decide +kernel
theorem term1144_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1144 realArithmetic V = V 1144 := by
  rw [term1144,term1143_correct V h,term773_correct V h]
  exact (h 1144 (.mul 1143 773) gate1144).symm
def term1145 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1138 A v) (term1144 A v)
private theorem gate1145 : checkedNodeGate 1145 (.add 1138 1144) = true := by decide +kernel
theorem term1145_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1145 realArithmetic V = V 1145 := by
  rw [term1145,term1138_correct V h,term1144_correct V h]
  exact (h 1145 (.add 1138 1144) gate1145).symm
def term1146 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term690 A v)
private theorem gate1146 : checkedNodeGate 1146 (.mul 451 690) = true := by decide +kernel
theorem term1146_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1146 realArithmetic V = V 1146 := by
  rw [term1146,term451_correct V h,term690_correct V h]
  exact (h 1146 (.mul 451 690) gate1146).symm
def term1147 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1146 A v) (term292 A v)
private theorem gate1147 : checkedNodeGate 1147 (.mul 1146 292) = true := by decide +kernel
theorem term1147_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1147 realArithmetic V = V 1147 := by
  rw [term1147,term1146_correct V h,term292_correct V h]
  exact (h 1147 (.mul 1146 292) gate1147).symm
def term1148 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term295 A v)
private theorem gate1148 : checkedNodeGate 1148 (.mul 455 295) = true := by decide +kernel
theorem term1148_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1148 realArithmetic V = V 1148 := by
  rw [term1148,term455_correct V h,term295_correct V h]
  exact (h 1148 (.mul 455 295) gate1148).symm
def term1149 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1147 A v) (term1148 A v)
private theorem gate1149 : checkedNodeGate 1149 (.add 1147 1148) = true := by decide +kernel
theorem term1149_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1149 realArithmetic V = V 1149 := by
  rw [term1149,term1147_correct V h,term1148_correct V h]
  exact (h 1149 (.add 1147 1148) gate1149).symm
def term1150 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1149 A v) (term126 A v)
private theorem gate1150 : checkedNodeGate 1150 (.mul 1149 126) = true := by decide +kernel
theorem term1150_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1150 realArithmetic V = V 1150 := by
  rw [term1150,term1149_correct V h,term126_correct V h]
  exact (h 1150 (.mul 1149 126) gate1150).symm
def term1151 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1150 A v) (term782 A v)
private theorem gate1151 : checkedNodeGate 1151 (.mul 1150 782) = true := by decide +kernel
theorem term1151_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1151 realArithmetic V = V 1151 := by
  rw [term1151,term1150_correct V h,term782_correct V h]
  exact (h 1151 (.mul 1150 782) gate1151).symm
def term1152 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1145 A v) (term1151 A v)
private theorem gate1152 : checkedNodeGate 1152 (.add 1145 1151) = true := by decide +kernel
theorem term1152_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1152 realArithmetic V = V 1152 := by
  rw [term1152,term1145_correct V h,term1151_correct V h]
  exact (h 1152 (.add 1145 1151) gate1152).symm
def term1153 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term707 A v)
private theorem gate1153 : checkedNodeGate 1153 (.mul 451 707) = true := by decide +kernel
theorem term1153_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1153 realArithmetic V = V 1153 := by
  rw [term1153,term451_correct V h,term707_correct V h]
  exact (h 1153 (.mul 451 707) gate1153).symm
def term1154 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1153 A v) (term307 A v)
private theorem gate1154 : checkedNodeGate 1154 (.mul 1153 307) = true := by decide +kernel
theorem term1154_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1154 realArithmetic V = V 1154 := by
  rw [term1154,term1153_correct V h,term307_correct V h]
  exact (h 1154 (.mul 1153 307) gate1154).symm
def term1155 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term311 A v)
private theorem gate1155 : checkedNodeGate 1155 (.mul 455 311) = true := by decide +kernel
theorem term1155_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1155 realArithmetic V = V 1155 := by
  rw [term1155,term455_correct V h,term311_correct V h]
  exact (h 1155 (.mul 455 311) gate1155).symm
def term1156 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1154 A v) (term1155 A v)
private theorem gate1156 : checkedNodeGate 1156 (.add 1154 1155) = true := by decide +kernel
theorem term1156_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1156 realArithmetic V = V 1156 := by
  rw [term1156,term1154_correct V h,term1155_correct V h]
  exact (h 1156 (.add 1154 1155) gate1156).symm
end Smale7.C07
