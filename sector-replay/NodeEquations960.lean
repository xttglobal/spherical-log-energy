/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations896
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term1029 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 132
private theorem gate1029 : checkedNodeGate 1029 (.constant (132:ℚ)) = true := by decide +kernel
theorem term1029_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1029 realArithmetic V = V 1029 := by
  rw [term1029]
  have hh := h 1029 (.constant (132:ℚ)) gate1029
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1030 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1029 A v)
private theorem gate1030 : checkedNodeGate 1030 (.mul 435 1029) = true := by decide +kernel
theorem term1030_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1030 realArithmetic V = V 1030 := by
  rw [term1030,term435_correct V h,term1029_correct V h]
  exact (h 1030 (.mul 435 1029) gate1030).symm
def term1031 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1030 A v) (term467 A v)
private theorem gate1031 : checkedNodeGate 1031 (.mul 1030 467) = true := by decide +kernel
theorem term1031_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1031 realArithmetic V = V 1031 := by
  rw [term1031,term1030_correct V h,term467_correct V h]
  exact (h 1031 (.mul 1030 467) gate1031).symm
def term1032 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term480 A v)
private theorem gate1032 : checkedNodeGate 1032 (.mul 439 480) = true := by decide +kernel
theorem term1032_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1032 realArithmetic V = V 1032 := by
  rw [term1032,term439_correct V h,term480_correct V h]
  exact (h 1032 (.mul 439 480) gate1032).symm
def term1033 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1031 A v) (term1032 A v)
private theorem gate1033 : checkedNodeGate 1033 (.add 1031 1032) = true := by decide +kernel
theorem term1033_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1033 realArithmetic V = V 1033 := by
  rw [term1033,term1031_correct V h,term1032_correct V h]
  exact (h 1033 (.add 1031 1032) gate1033).symm
def term1034 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1033 A v) (term126 A v)
private theorem gate1034 : checkedNodeGate 1034 (.mul 1033 126) = true := by decide +kernel
theorem term1034_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1034 realArithmetic V = V 1034 := by
  rw [term1034,term1033_correct V h,term126_correct V h]
  exact (h 1034 (.mul 1033 126) gate1034).symm
def term1035 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 68
private theorem gate1035 : checkedNodeGate 1035 (.constant (68:ℚ)) = true := by decide +kernel
theorem term1035_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1035 realArithmetic V = V 1035 := by
  rw [term1035]
  have hh := h 1035 (.constant (68:ℚ)) gate1035
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1036 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term1035 A v)
private theorem gate1036 : checkedNodeGate 1036 (.inv 1035) = true := by decide +kernel
theorem term1036_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1036 realArithmetic V = V 1036 := by
  rw [term1036,term1035_correct V h]
  exact (h 1036 (.inv 1035) gate1036).symm
def term1037 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1034 A v) (term1036 A v)
private theorem gate1037 : checkedNodeGate 1037 (.mul 1034 1036) = true := by decide +kernel
theorem term1037_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1037 realArithmetic V = V 1037 := by
  rw [term1037,term1034_correct V h,term1036_correct V h]
  exact (h 1037 (.mul 1034 1036) gate1037).symm
def term1038 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1028 A v) (term1037 A v)
private theorem gate1038 : checkedNodeGate 1038 (.add 1028 1037) = true := by decide +kernel
theorem term1038_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1038 realArithmetic V = V 1038 := by
  rw [term1038,term1028_correct V h,term1037_correct V h]
  exact (h 1038 (.add 1028 1037) gate1038).symm
def term1039 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 396
private theorem gate1039 : checkedNodeGate 1039 (.constant (396:ℚ)) = true := by decide +kernel
theorem term1039_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1039 realArithmetic V = V 1039 := by
  rw [term1039]
  have hh := h 1039 (.constant (396:ℚ)) gate1039
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1040 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1039 A v)
private theorem gate1040 : checkedNodeGate 1040 (.mul 435 1039) = true := by decide +kernel
theorem term1040_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1040 realArithmetic V = V 1040 := by
  rw [term1040,term435_correct V h,term1039_correct V h]
  exact (h 1040 (.mul 435 1039) gate1040).symm
def term1041 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1040 A v) (term275 A v)
private theorem gate1041 : checkedNodeGate 1041 (.mul 1040 275) = true := by decide +kernel
theorem term1041_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1041 realArithmetic V = V 1041 := by
  rw [term1041,term1040_correct V h,term275_correct V h]
  exact (h 1041 (.mul 1040 275) gate1041).symm
def term1042 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term279 A v)
private theorem gate1042 : checkedNodeGate 1042 (.mul 439 279) = true := by decide +kernel
theorem term1042_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1042 realArithmetic V = V 1042 := by
  rw [term1042,term439_correct V h,term279_correct V h]
  exact (h 1042 (.mul 439 279) gate1042).symm
def term1043 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1041 A v) (term1042 A v)
private theorem gate1043 : checkedNodeGate 1043 (.add 1041 1042) = true := by decide +kernel
theorem term1043_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1043 realArithmetic V = V 1043 := by
  rw [term1043,term1041_correct V h,term1042_correct V h]
  exact (h 1043 (.add 1041 1042) gate1043).symm
def term1044 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1043 A v) (term126 A v)
private theorem gate1044 : checkedNodeGate 1044 (.mul 1043 126) = true := by decide +kernel
theorem term1044_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1044 realArithmetic V = V 1044 := by
  rw [term1044,term1043_correct V h,term126_correct V h]
  exact (h 1044 (.mul 1043 126) gate1044).symm
def term1045 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1044 A v) (term713 A v)
private theorem gate1045 : checkedNodeGate 1045 (.mul 1044 713) = true := by decide +kernel
theorem term1045_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1045 realArithmetic V = V 1045 := by
  rw [term1045,term1044_correct V h,term713_correct V h]
  exact (h 1045 (.mul 1044 713) gate1045).symm
def term1046 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1038 A v) (term1045 A v)
private theorem gate1046 : checkedNodeGate 1046 (.add 1038 1045) = true := by decide +kernel
theorem term1046_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1046 realArithmetic V = V 1046 := by
  rw [term1046,term1038_correct V h,term1045_correct V h]
  exact (h 1046 (.add 1038 1045) gate1046).symm
def term1047 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 792
private theorem gate1047 : checkedNodeGate 1047 (.constant (792:ℚ)) = true := by decide +kernel
theorem term1047_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1047 realArithmetic V = V 1047 := by
  rw [term1047]
  have hh := h 1047 (.constant (792:ℚ)) gate1047
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1048 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1047 A v)
private theorem gate1048 : checkedNodeGate 1048 (.mul 435 1047) = true := by decide +kernel
theorem term1048_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1048 realArithmetic V = V 1048 := by
  rw [term1048,term435_correct V h,term1047_correct V h]
  exact (h 1048 (.mul 435 1047) gate1048).symm
def term1049 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1048 A v) (term292 A v)
private theorem gate1049 : checkedNodeGate 1049 (.mul 1048 292) = true := by decide +kernel
theorem term1049_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1049 realArithmetic V = V 1049 := by
  rw [term1049,term1048_correct V h,term292_correct V h]
  exact (h 1049 (.mul 1048 292) gate1049).symm
def term1050 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term295 A v)
private theorem gate1050 : checkedNodeGate 1050 (.mul 439 295) = true := by decide +kernel
theorem term1050_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1050 realArithmetic V = V 1050 := by
  rw [term1050,term439_correct V h,term295_correct V h]
  exact (h 1050 (.mul 439 295) gate1050).symm
def term1051 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1049 A v) (term1050 A v)
private theorem gate1051 : checkedNodeGate 1051 (.add 1049 1050) = true := by decide +kernel
theorem term1051_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1051 realArithmetic V = V 1051 := by
  rw [term1051,term1049_correct V h,term1050_correct V h]
  exact (h 1051 (.add 1049 1050) gate1051).symm
def term1052 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1051 A v) (term126 A v)
private theorem gate1052 : checkedNodeGate 1052 (.mul 1051 126) = true := by decide +kernel
theorem term1052_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1052 realArithmetic V = V 1052 := by
  rw [term1052,term1051_correct V h,term126_correct V h]
  exact (h 1052 (.mul 1051 126) gate1052).symm
def term1053 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1052 A v) (term773 A v)
private theorem gate1053 : checkedNodeGate 1053 (.mul 1052 773) = true := by decide +kernel
theorem term1053_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1053 realArithmetic V = V 1053 := by
  rw [term1053,term1052_correct V h,term773_correct V h]
  exact (h 1053 (.mul 1052 773) gate1053).symm
def term1054 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1046 A v) (term1053 A v)
private theorem gate1054 : checkedNodeGate 1054 (.add 1046 1053) = true := by decide +kernel
theorem term1054_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1054 realArithmetic V = V 1054 := by
  rw [term1054,term1046_correct V h,term1053_correct V h]
  exact (h 1054 (.add 1046 1053) gate1054).symm
def term1055 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1188
private theorem gate1055 : checkedNodeGate 1055 (.constant (1188:ℚ)) = true := by decide +kernel
theorem term1055_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1055 realArithmetic V = V 1055 := by
  rw [term1055]
  have hh := h 1055 (.constant (1188:ℚ)) gate1055
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1056 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1055 A v)
private theorem gate1056 : checkedNodeGate 1056 (.mul 435 1055) = true := by decide +kernel
theorem term1056_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1056 realArithmetic V = V 1056 := by
  rw [term1056,term435_correct V h,term1055_correct V h]
  exact (h 1056 (.mul 435 1055) gate1056).symm
def term1057 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1056 A v) (term307 A v)
private theorem gate1057 : checkedNodeGate 1057 (.mul 1056 307) = true := by decide +kernel
theorem term1057_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1057 realArithmetic V = V 1057 := by
  rw [term1057,term1056_correct V h,term307_correct V h]
  exact (h 1057 (.mul 1056 307) gate1057).symm
def term1058 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term311 A v)
private theorem gate1058 : checkedNodeGate 1058 (.mul 439 311) = true := by decide +kernel
theorem term1058_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1058 realArithmetic V = V 1058 := by
  rw [term1058,term439_correct V h,term311_correct V h]
  exact (h 1058 (.mul 439 311) gate1058).symm
def term1059 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1057 A v) (term1058 A v)
private theorem gate1059 : checkedNodeGate 1059 (.add 1057 1058) = true := by decide +kernel
theorem term1059_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1059 realArithmetic V = V 1059 := by
  rw [term1059,term1057_correct V h,term1058_correct V h]
  exact (h 1059 (.add 1057 1058) gate1059).symm
def term1060 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1059 A v) (term126 A v)
private theorem gate1060 : checkedNodeGate 1060 (.mul 1059 126) = true := by decide +kernel
theorem term1060_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1060 realArithmetic V = V 1060 := by
  rw [term1060,term1059_correct V h,term126_correct V h]
  exact (h 1060 (.mul 1059 126) gate1060).symm
def term1061 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1060 A v) (term782 A v)
private theorem gate1061 : checkedNodeGate 1061 (.mul 1060 782) = true := by decide +kernel
theorem term1061_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1061 realArithmetic V = V 1061 := by
  rw [term1061,term1060_correct V h,term782_correct V h]
  exact (h 1061 (.mul 1060 782) gate1061).symm
def term1062 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1054 A v) (term1061 A v)
private theorem gate1062 : checkedNodeGate 1062 (.add 1054 1061) = true := by decide +kernel
theorem term1062_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1062 realArithmetic V = V 1062 := by
  rw [term1062,term1054_correct V h,term1061_correct V h]
  exact (h 1062 (.add 1054 1061) gate1062).symm
def term1063 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1584
private theorem gate1063 : checkedNodeGate 1063 (.constant (1584:ℚ)) = true := by decide +kernel
theorem term1063_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1063 realArithmetic V = V 1063 := by
  rw [term1063]
  have hh := h 1063 (.constant (1584:ℚ)) gate1063
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1064 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1063 A v)
private theorem gate1064 : checkedNodeGate 1064 (.mul 435 1063) = true := by decide +kernel
theorem term1064_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1064 realArithmetic V = V 1064 := by
  rw [term1064,term435_correct V h,term1063_correct V h]
  exact (h 1064 (.mul 435 1063) gate1064).symm
def term1065 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1064 A v) (term323 A v)
private theorem gate1065 : checkedNodeGate 1065 (.mul 1064 323) = true := by decide +kernel
theorem term1065_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1065 realArithmetic V = V 1065 := by
  rw [term1065,term1064_correct V h,term323_correct V h]
  exact (h 1065 (.mul 1064 323) gate1065).symm
def term1066 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term327 A v)
private theorem gate1066 : checkedNodeGate 1066 (.mul 439 327) = true := by decide +kernel
theorem term1066_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1066 realArithmetic V = V 1066 := by
  rw [term1066,term439_correct V h,term327_correct V h]
  exact (h 1066 (.mul 439 327) gate1066).symm
def term1067 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1065 A v) (term1066 A v)
private theorem gate1067 : checkedNodeGate 1067 (.add 1065 1066) = true := by decide +kernel
theorem term1067_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1067 realArithmetic V = V 1067 := by
  rw [term1067,term1065_correct V h,term1066_correct V h]
  exact (h 1067 (.add 1065 1066) gate1067).symm
def term1068 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1067 A v) (term126 A v)
private theorem gate1068 : checkedNodeGate 1068 (.mul 1067 126) = true := by decide +kernel
theorem term1068_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1068 realArithmetic V = V 1068 := by
  rw [term1068,term1067_correct V h,term126_correct V h]
  exact (h 1068 (.mul 1067 126) gate1068).symm
def term1069 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1068 A v) (term847 A v)
private theorem gate1069 : checkedNodeGate 1069 (.mul 1068 847) = true := by decide +kernel
theorem term1069_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1069 realArithmetic V = V 1069 := by
  rw [term1069,term1068_correct V h,term847_correct V h]
  exact (h 1069 (.mul 1068 847) gate1069).symm
def term1070 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1062 A v) (term1069 A v)
private theorem gate1070 : checkedNodeGate 1070 (.add 1062 1069) = true := by decide +kernel
theorem term1070_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1070 realArithmetic V = V 1070 := by
  rw [term1070,term1062_correct V h,term1069_correct V h]
  exact (h 1070 (.add 1062 1069) gate1070).symm
def term1071 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1980
private theorem gate1071 : checkedNodeGate 1071 (.constant (1980:ℚ)) = true := by decide +kernel
theorem term1071_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1071 realArithmetic V = V 1071 := by
  rw [term1071]
  have hh := h 1071 (.constant (1980:ℚ)) gate1071
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1072 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1071 A v)
private theorem gate1072 : checkedNodeGate 1072 (.mul 435 1071) = true := by decide +kernel
theorem term1072_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1072 realArithmetic V = V 1072 := by
  rw [term1072,term435_correct V h,term1071_correct V h]
  exact (h 1072 (.mul 435 1071) gate1072).symm
def term1073 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1072 A v) (term339 A v)
private theorem gate1073 : checkedNodeGate 1073 (.mul 1072 339) = true := by decide +kernel
theorem term1073_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1073 realArithmetic V = V 1073 := by
  rw [term1073,term1072_correct V h,term339_correct V h]
  exact (h 1073 (.mul 1072 339) gate1073).symm
def term1074 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term343 A v)
private theorem gate1074 : checkedNodeGate 1074 (.mul 439 343) = true := by decide +kernel
theorem term1074_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1074 realArithmetic V = V 1074 := by
  rw [term1074,term439_correct V h,term343_correct V h]
  exact (h 1074 (.mul 439 343) gate1074).symm
def term1075 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1073 A v) (term1074 A v)
private theorem gate1075 : checkedNodeGate 1075 (.add 1073 1074) = true := by decide +kernel
theorem term1075_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1075 realArithmetic V = V 1075 := by
  rw [term1075,term1073_correct V h,term1074_correct V h]
  exact (h 1075 (.add 1073 1074) gate1075).symm
def term1076 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1075 A v) (term126 A v)
private theorem gate1076 : checkedNodeGate 1076 (.mul 1075 126) = true := by decide +kernel
theorem term1076_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1076 realArithmetic V = V 1076 := by
  rw [term1076,term1075_correct V h,term126_correct V h]
  exact (h 1076 (.mul 1075 126) gate1076).symm
def term1077 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1076 A v) (term856 A v)
private theorem gate1077 : checkedNodeGate 1077 (.mul 1076 856) = true := by decide +kernel
theorem term1077_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1077 realArithmetic V = V 1077 := by
  rw [term1077,term1076_correct V h,term856_correct V h]
  exact (h 1077 (.mul 1076 856) gate1077).symm
def term1078 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1070 A v) (term1077 A v)
private theorem gate1078 : checkedNodeGate 1078 (.add 1070 1077) = true := by decide +kernel
theorem term1078_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1078 realArithmetic V = V 1078 := by
  rw [term1078,term1070_correct V h,term1077_correct V h]
  exact (h 1078 (.add 1070 1077) gate1078).symm
def term1079 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2376
private theorem gate1079 : checkedNodeGate 1079 (.constant (2376:ℚ)) = true := by decide +kernel
theorem term1079_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1079 realArithmetic V = V 1079 := by
  rw [term1079]
  have hh := h 1079 (.constant (2376:ℚ)) gate1079
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1080 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1079 A v)
private theorem gate1080 : checkedNodeGate 1080 (.mul 435 1079) = true := by decide +kernel
theorem term1080_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1080 realArithmetic V = V 1080 := by
  rw [term1080,term435_correct V h,term1079_correct V h]
  exact (h 1080 (.mul 435 1079) gate1080).symm
def term1081 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1080 A v) (term355 A v)
private theorem gate1081 : checkedNodeGate 1081 (.mul 1080 355) = true := by decide +kernel
theorem term1081_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1081 realArithmetic V = V 1081 := by
  rw [term1081,term1080_correct V h,term355_correct V h]
  exact (h 1081 (.mul 1080 355) gate1081).symm
def term1082 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term359 A v)
private theorem gate1082 : checkedNodeGate 1082 (.mul 439 359) = true := by decide +kernel
theorem term1082_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1082 realArithmetic V = V 1082 := by
  rw [term1082,term439_correct V h,term359_correct V h]
  exact (h 1082 (.mul 439 359) gate1082).symm
def term1083 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1081 A v) (term1082 A v)
private theorem gate1083 : checkedNodeGate 1083 (.add 1081 1082) = true := by decide +kernel
theorem term1083_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1083 realArithmetic V = V 1083 := by
  rw [term1083,term1081_correct V h,term1082_correct V h]
  exact (h 1083 (.add 1081 1082) gate1083).symm
def term1084 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1083 A v) (term126 A v)
private theorem gate1084 : checkedNodeGate 1084 (.mul 1083 126) = true := by decide +kernel
theorem term1084_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1084 realArithmetic V = V 1084 := by
  rw [term1084,term1083_correct V h,term126_correct V h]
  exact (h 1084 (.mul 1083 126) gate1084).symm
def term1085 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1084 A v) (term928 A v)
private theorem gate1085 : checkedNodeGate 1085 (.mul 1084 928) = true := by decide +kernel
theorem term1085_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1085 realArithmetic V = V 1085 := by
  rw [term1085,term1084_correct V h,term928_correct V h]
  exact (h 1085 (.mul 1084 928) gate1085).symm
def term1086 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1078 A v) (term1085 A v)
private theorem gate1086 : checkedNodeGate 1086 (.add 1078 1085) = true := by decide +kernel
theorem term1086_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1086 realArithmetic V = V 1086 := by
  rw [term1086,term1078_correct V h,term1085_correct V h]
  exact (h 1086 (.add 1078 1085) gate1086).symm
def term1087 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2772
private theorem gate1087 : checkedNodeGate 1087 (.constant (2772:ℚ)) = true := by decide +kernel
theorem term1087_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1087 realArithmetic V = V 1087 := by
  rw [term1087]
  have hh := h 1087 (.constant (2772:ℚ)) gate1087
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1088 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term1087 A v)
private theorem gate1088 : checkedNodeGate 1088 (.mul 435 1087) = true := by decide +kernel
theorem term1088_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1088 realArithmetic V = V 1088 := by
  rw [term1088,term435_correct V h,term1087_correct V h]
  exact (h 1088 (.mul 435 1087) gate1088).symm
def term1089 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1088 A v) (term371 A v)
private theorem gate1089 : checkedNodeGate 1089 (.mul 1088 371) = true := by decide +kernel
theorem term1089_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1089 realArithmetic V = V 1089 := by
  rw [term1089,term1088_correct V h,term371_correct V h]
  exact (h 1089 (.mul 1088 371) gate1089).symm
def term1090 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term439 A v) (term375 A v)
private theorem gate1090 : checkedNodeGate 1090 (.mul 439 375) = true := by decide +kernel
theorem term1090_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1090 realArithmetic V = V 1090 := by
  rw [term1090,term439_correct V h,term375_correct V h]
  exact (h 1090 (.mul 439 375) gate1090).symm
def term1091 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1089 A v) (term1090 A v)
private theorem gate1091 : checkedNodeGate 1091 (.add 1089 1090) = true := by decide +kernel
theorem term1091_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1091 realArithmetic V = V 1091 := by
  rw [term1091,term1089_correct V h,term1090_correct V h]
  exact (h 1091 (.add 1089 1090) gate1091).symm
def term1092 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1091 A v) (term126 A v)
private theorem gate1092 : checkedNodeGate 1092 (.mul 1091 126) = true := by decide +kernel
theorem term1092_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1092 realArithmetic V = V 1092 := by
  rw [term1092,term1091_correct V h,term126_correct V h]
  exact (h 1092 (.mul 1091 126) gate1092).symm
end Smale7.C07
