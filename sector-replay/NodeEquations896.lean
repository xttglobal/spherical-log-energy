/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations832
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term965 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term964 A v) (term307 A v)
private theorem gate965 : checkedNodeGate 965 (.mul 964 307) = true := by decide +kernel
theorem term965_correct (V : ℕ → ℝ) (h : NodeEquations V) : term965 realArithmetic V = V 965 := by
  rw [term965,term964_correct V h,term307_correct V h]
  exact (h 965 (.mul 964 307) gate965).symm
def term966 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term311 A v)
private theorem gate966 : checkedNodeGate 966 (.mul 423 311) = true := by decide +kernel
theorem term966_correct (V : ℕ → ℝ) (h : NodeEquations V) : term966 realArithmetic V = V 966 := by
  rw [term966,term423_correct V h,term311_correct V h]
  exact (h 966 (.mul 423 311) gate966).symm
def term967 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term965 A v) (term966 A v)
private theorem gate967 : checkedNodeGate 967 (.add 965 966) = true := by decide +kernel
theorem term967_correct (V : ℕ → ℝ) (h : NodeEquations V) : term967 realArithmetic V = V 967 := by
  rw [term967,term965_correct V h,term966_correct V h]
  exact (h 967 (.add 965 966) gate967).symm
def term968 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term967 A v) (term126 A v)
private theorem gate968 : checkedNodeGate 968 (.mul 967 126) = true := by decide +kernel
theorem term968_correct (V : ℕ → ℝ) (h : NodeEquations V) : term968 realArithmetic V = V 968 := by
  rw [term968,term967_correct V h,term126_correct V h]
  exact (h 968 (.mul 967 126) gate968).symm
def term969 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term968 A v) (term773 A v)
private theorem gate969 : checkedNodeGate 969 (.mul 968 773) = true := by decide +kernel
theorem term969_correct (V : ℕ → ℝ) (h : NodeEquations V) : term969 realArithmetic V = V 969 := by
  rw [term969,term968_correct V h,term773_correct V h]
  exact (h 969 (.mul 968 773) gate969).symm
def term970 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term963 A v) (term969 A v)
private theorem gate970 : checkedNodeGate 970 (.add 963 969) = true := by decide +kernel
theorem term970_correct (V : ℕ → ℝ) (h : NodeEquations V) : term970 realArithmetic V = V 970 := by
  rw [term970,term963_correct V h,term969_correct V h]
  exact (h 970 (.add 963 969) gate970).symm
def term971 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term824 A v)
private theorem gate971 : checkedNodeGate 971 (.mul 419 824) = true := by decide +kernel
theorem term971_correct (V : ℕ → ℝ) (h : NodeEquations V) : term971 realArithmetic V = V 971 := by
  rw [term971,term419_correct V h,term824_correct V h]
  exact (h 971 (.mul 419 824) gate971).symm
def term972 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term971 A v) (term323 A v)
private theorem gate972 : checkedNodeGate 972 (.mul 971 323) = true := by decide +kernel
theorem term972_correct (V : ℕ → ℝ) (h : NodeEquations V) : term972 realArithmetic V = V 972 := by
  rw [term972,term971_correct V h,term323_correct V h]
  exact (h 972 (.mul 971 323) gate972).symm
def term973 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term327 A v)
private theorem gate973 : checkedNodeGate 973 (.mul 423 327) = true := by decide +kernel
theorem term973_correct (V : ℕ → ℝ) (h : NodeEquations V) : term973 realArithmetic V = V 973 := by
  rw [term973,term423_correct V h,term327_correct V h]
  exact (h 973 (.mul 423 327) gate973).symm
def term974 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term972 A v) (term973 A v)
private theorem gate974 : checkedNodeGate 974 (.add 972 973) = true := by decide +kernel
theorem term974_correct (V : ℕ → ℝ) (h : NodeEquations V) : term974 realArithmetic V = V 974 := by
  rw [term974,term972_correct V h,term973_correct V h]
  exact (h 974 (.add 972 973) gate974).symm
def term975 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term974 A v) (term126 A v)
private theorem gate975 : checkedNodeGate 975 (.mul 974 126) = true := by decide +kernel
theorem term975_correct (V : ℕ → ℝ) (h : NodeEquations V) : term975 realArithmetic V = V 975 := by
  rw [term975,term974_correct V h,term126_correct V h]
  exact (h 975 (.mul 974 126) gate975).symm
def term976 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term975 A v) (term782 A v)
private theorem gate976 : checkedNodeGate 976 (.mul 975 782) = true := by decide +kernel
theorem term976_correct (V : ℕ → ℝ) (h : NodeEquations V) : term976 realArithmetic V = V 976 := by
  rw [term976,term975_correct V h,term782_correct V h]
  exact (h 976 (.mul 975 782) gate976).symm
def term977 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term970 A v) (term976 A v)
private theorem gate977 : checkedNodeGate 977 (.add 970 976) = true := by decide +kernel
theorem term977_correct (V : ℕ → ℝ) (h : NodeEquations V) : term977 realArithmetic V = V 977 := by
  rw [term977,term970_correct V h,term976_correct V h]
  exact (h 977 (.add 970 976) gate977).symm
def term978 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1800
private theorem gate978 : checkedNodeGate 978 (.constant (1800:ℚ)) = true := by decide +kernel
theorem term978_correct (V : ℕ → ℝ) (h : NodeEquations V) : term978 realArithmetic V = V 978 := by
  rw [term978]
  have hh := h 978 (.constant (1800:ℚ)) gate978
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term979 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term978 A v)
private theorem gate979 : checkedNodeGate 979 (.mul 419 978) = true := by decide +kernel
theorem term979_correct (V : ℕ → ℝ) (h : NodeEquations V) : term979 realArithmetic V = V 979 := by
  rw [term979,term419_correct V h,term978_correct V h]
  exact (h 979 (.mul 419 978) gate979).symm
def term980 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term979 A v) (term339 A v)
private theorem gate980 : checkedNodeGate 980 (.mul 979 339) = true := by decide +kernel
theorem term980_correct (V : ℕ → ℝ) (h : NodeEquations V) : term980 realArithmetic V = V 980 := by
  rw [term980,term979_correct V h,term339_correct V h]
  exact (h 980 (.mul 979 339) gate980).symm
def term981 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term343 A v)
private theorem gate981 : checkedNodeGate 981 (.mul 423 343) = true := by decide +kernel
theorem term981_correct (V : ℕ → ℝ) (h : NodeEquations V) : term981 realArithmetic V = V 981 := by
  rw [term981,term423_correct V h,term343_correct V h]
  exact (h 981 (.mul 423 343) gate981).symm
def term982 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term980 A v) (term981 A v)
private theorem gate982 : checkedNodeGate 982 (.add 980 981) = true := by decide +kernel
theorem term982_correct (V : ℕ → ℝ) (h : NodeEquations V) : term982 realArithmetic V = V 982 := by
  rw [term982,term980_correct V h,term981_correct V h]
  exact (h 982 (.add 980 981) gate982).symm
def term983 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term982 A v) (term126 A v)
private theorem gate983 : checkedNodeGate 983 (.mul 982 126) = true := by decide +kernel
theorem term983_correct (V : ℕ → ℝ) (h : NodeEquations V) : term983 realArithmetic V = V 983 := by
  rw [term983,term982_correct V h,term126_correct V h]
  exact (h 983 (.mul 982 126) gate983).symm
def term984 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term983 A v) (term847 A v)
private theorem gate984 : checkedNodeGate 984 (.mul 983 847) = true := by decide +kernel
theorem term984_correct (V : ℕ → ℝ) (h : NodeEquations V) : term984 realArithmetic V = V 984 := by
  rw [term984,term983_correct V h,term847_correct V h]
  exact (h 984 (.mul 983 847) gate984).symm
def term985 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term977 A v) (term984 A v)
private theorem gate985 : checkedNodeGate 985 (.add 977 984) = true := by decide +kernel
theorem term985_correct (V : ℕ → ℝ) (h : NodeEquations V) : term985 realArithmetic V = V 985 := by
  rw [term985,term977_correct V h,term984_correct V h]
  exact (h 985 (.add 977 984) gate985).symm
def term986 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2160
private theorem gate986 : checkedNodeGate 986 (.constant (2160:ℚ)) = true := by decide +kernel
theorem term986_correct (V : ℕ → ℝ) (h : NodeEquations V) : term986 realArithmetic V = V 986 := by
  rw [term986]
  have hh := h 986 (.constant (2160:ℚ)) gate986
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term987 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term986 A v)
private theorem gate987 : checkedNodeGate 987 (.mul 419 986) = true := by decide +kernel
theorem term987_correct (V : ℕ → ℝ) (h : NodeEquations V) : term987 realArithmetic V = V 987 := by
  rw [term987,term419_correct V h,term986_correct V h]
  exact (h 987 (.mul 419 986) gate987).symm
def term988 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term987 A v) (term355 A v)
private theorem gate988 : checkedNodeGate 988 (.mul 987 355) = true := by decide +kernel
theorem term988_correct (V : ℕ → ℝ) (h : NodeEquations V) : term988 realArithmetic V = V 988 := by
  rw [term988,term987_correct V h,term355_correct V h]
  exact (h 988 (.mul 987 355) gate988).symm
def term989 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term359 A v)
private theorem gate989 : checkedNodeGate 989 (.mul 423 359) = true := by decide +kernel
theorem term989_correct (V : ℕ → ℝ) (h : NodeEquations V) : term989 realArithmetic V = V 989 := by
  rw [term989,term423_correct V h,term359_correct V h]
  exact (h 989 (.mul 423 359) gate989).symm
def term990 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term988 A v) (term989 A v)
private theorem gate990 : checkedNodeGate 990 (.add 988 989) = true := by decide +kernel
theorem term990_correct (V : ℕ → ℝ) (h : NodeEquations V) : term990 realArithmetic V = V 990 := by
  rw [term990,term988_correct V h,term989_correct V h]
  exact (h 990 (.add 988 989) gate990).symm
def term991 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term990 A v) (term126 A v)
private theorem gate991 : checkedNodeGate 991 (.mul 990 126) = true := by decide +kernel
theorem term991_correct (V : ℕ → ℝ) (h : NodeEquations V) : term991 realArithmetic V = V 991 := by
  rw [term991,term990_correct V h,term126_correct V h]
  exact (h 991 (.mul 990 126) gate991).symm
def term992 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term991 A v) (term856 A v)
private theorem gate992 : checkedNodeGate 992 (.mul 991 856) = true := by decide +kernel
theorem term992_correct (V : ℕ → ℝ) (h : NodeEquations V) : term992 realArithmetic V = V 992 := by
  rw [term992,term991_correct V h,term856_correct V h]
  exact (h 992 (.mul 991 856) gate992).symm
def term993 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term985 A v) (term992 A v)
private theorem gate993 : checkedNodeGate 993 (.add 985 992) = true := by decide +kernel
theorem term993_correct (V : ℕ → ℝ) (h : NodeEquations V) : term993 realArithmetic V = V 993 := by
  rw [term993,term985_correct V h,term992_correct V h]
  exact (h 993 (.add 985 992) gate993).symm
def term994 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2520
private theorem gate994 : checkedNodeGate 994 (.constant (2520:ℚ)) = true := by decide +kernel
theorem term994_correct (V : ℕ → ℝ) (h : NodeEquations V) : term994 realArithmetic V = V 994 := by
  rw [term994]
  have hh := h 994 (.constant (2520:ℚ)) gate994
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term995 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term994 A v)
private theorem gate995 : checkedNodeGate 995 (.mul 419 994) = true := by decide +kernel
theorem term995_correct (V : ℕ → ℝ) (h : NodeEquations V) : term995 realArithmetic V = V 995 := by
  rw [term995,term419_correct V h,term994_correct V h]
  exact (h 995 (.mul 419 994) gate995).symm
def term996 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term995 A v) (term371 A v)
private theorem gate996 : checkedNodeGate 996 (.mul 995 371) = true := by decide +kernel
theorem term996_correct (V : ℕ → ℝ) (h : NodeEquations V) : term996 realArithmetic V = V 996 := by
  rw [term996,term995_correct V h,term371_correct V h]
  exact (h 996 (.mul 995 371) gate996).symm
def term997 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term375 A v)
private theorem gate997 : checkedNodeGate 997 (.mul 423 375) = true := by decide +kernel
theorem term997_correct (V : ℕ → ℝ) (h : NodeEquations V) : term997 realArithmetic V = V 997 := by
  rw [term997,term423_correct V h,term375_correct V h]
  exact (h 997 (.mul 423 375) gate997).symm
def term998 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term996 A v) (term997 A v)
private theorem gate998 : checkedNodeGate 998 (.add 996 997) = true := by decide +kernel
theorem term998_correct (V : ℕ → ℝ) (h : NodeEquations V) : term998 realArithmetic V = V 998 := by
  rw [term998,term996_correct V h,term997_correct V h]
  exact (h 998 (.add 996 997) gate998).symm
def term999 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term998 A v) (term126 A v)
private theorem gate999 : checkedNodeGate 999 (.mul 998 126) = true := by decide +kernel
theorem term999_correct (V : ℕ → ℝ) (h : NodeEquations V) : term999 realArithmetic V = V 999 := by
  rw [term999,term998_correct V h,term126_correct V h]
  exact (h 999 (.mul 998 126) gate999).symm
def term1000 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term999 A v) (term928 A v)
private theorem gate1000 : checkedNodeGate 1000 (.mul 999 928) = true := by decide +kernel
theorem term1000_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1000 realArithmetic V = V 1000 := by
  rw [term1000,term999_correct V h,term928_correct V h]
  exact (h 1000 (.mul 999 928) gate1000).symm
def term1001 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term993 A v) (term1000 A v)
private theorem gate1001 : checkedNodeGate 1001 (.add 993 1000) = true := by decide +kernel
theorem term1001_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1001 realArithmetic V = V 1001 := by
  rw [term1001,term993_correct V h,term1000_correct V h]
  exact (h 1001 (.add 993 1000) gate1001).symm
def term1002 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2880
private theorem gate1002 : checkedNodeGate 1002 (.constant (2880:ℚ)) = true := by decide +kernel
theorem term1002_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1002 realArithmetic V = V 1002 := by
  rw [term1002]
  have hh := h 1002 (.constant (2880:ℚ)) gate1002
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1003 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term1002 A v)
private theorem gate1003 : checkedNodeGate 1003 (.mul 419 1002) = true := by decide +kernel
theorem term1003_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1003 realArithmetic V = V 1003 := by
  rw [term1003,term419_correct V h,term1002_correct V h]
  exact (h 1003 (.mul 419 1002) gate1003).symm
def term1004 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1003 A v) (term387 A v)
private theorem gate1004 : checkedNodeGate 1004 (.mul 1003 387) = true := by decide +kernel
theorem term1004_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1004 realArithmetic V = V 1004 := by
  rw [term1004,term1003_correct V h,term387_correct V h]
  exact (h 1004 (.mul 1003 387) gate1004).symm
def term1005 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term391 A v)
private theorem gate1005 : checkedNodeGate 1005 (.mul 423 391) = true := by decide +kernel
theorem term1005_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1005 realArithmetic V = V 1005 := by
  rw [term1005,term423_correct V h,term391_correct V h]
  exact (h 1005 (.mul 423 391) gate1005).symm
def term1006 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1004 A v) (term1005 A v)
private theorem gate1006 : checkedNodeGate 1006 (.add 1004 1005) = true := by decide +kernel
theorem term1006_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1006 realArithmetic V = V 1006 := by
  rw [term1006,term1004_correct V h,term1005_correct V h]
  exact (h 1006 (.add 1004 1005) gate1006).symm
def term1007 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1006 A v) (term126 A v)
private theorem gate1007 : checkedNodeGate 1007 (.mul 1006 126) = true := by decide +kernel
theorem term1007_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1007 realArithmetic V = V 1007 := by
  rw [term1007,term1006_correct V h,term126_correct V h]
  exact (h 1007 (.mul 1006 126) gate1007).symm
def term1008 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1007 A v) (term937 A v)
private theorem gate1008 : checkedNodeGate 1008 (.mul 1007 937) = true := by decide +kernel
theorem term1008_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1008 realArithmetic V = V 1008 := by
  rw [term1008,term1007_correct V h,term937_correct V h]
  exact (h 1008 (.mul 1007 937) gate1008).symm
def term1009 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1001 A v) (term1008 A v)
private theorem gate1009 : checkedNodeGate 1009 (.add 1001 1008) = true := by decide +kernel
theorem term1009_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1009 realArithmetic V = V 1009 := by
  rw [term1009,term1001_correct V h,term1008_correct V h]
  exact (h 1009 (.add 1001 1008) gate1009).symm
def term1010 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3240
private theorem gate1010 : checkedNodeGate 1010 (.constant (3240:ℚ)) = true := by decide +kernel
theorem term1010_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1010 realArithmetic V = V 1010 := by
  rw [term1010]
  have hh := h 1010 (.constant (3240:ℚ)) gate1010
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1011 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term1010 A v)
private theorem gate1011 : checkedNodeGate 1011 (.mul 419 1010) = true := by decide +kernel
theorem term1011_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1011 realArithmetic V = V 1011 := by
  rw [term1011,term419_correct V h,term1010_correct V h]
  exact (h 1011 (.mul 419 1010) gate1011).symm
def term1012 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1011 A v) (term403 A v)
private theorem gate1012 : checkedNodeGate 1012 (.mul 1011 403) = true := by decide +kernel
theorem term1012_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1012 realArithmetic V = V 1012 := by
  rw [term1012,term1011_correct V h,term403_correct V h]
  exact (h 1012 (.mul 1011 403) gate1012).symm
def term1013 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term407 A v)
private theorem gate1013 : checkedNodeGate 1013 (.mul 423 407) = true := by decide +kernel
theorem term1013_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1013 realArithmetic V = V 1013 := by
  rw [term1013,term423_correct V h,term407_correct V h]
  exact (h 1013 (.mul 423 407) gate1013).symm
def term1014 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1012 A v) (term1013 A v)
private theorem gate1014 : checkedNodeGate 1014 (.add 1012 1013) = true := by decide +kernel
theorem term1014_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1014 realArithmetic V = V 1014 := by
  rw [term1014,term1012_correct V h,term1013_correct V h]
  exact (h 1014 (.add 1012 1013) gate1014).symm
def term1015 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1014 A v) (term126 A v)
private theorem gate1015 : checkedNodeGate 1015 (.mul 1014 126) = true := by decide +kernel
theorem term1015_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1015 realArithmetic V = V 1015 := by
  rw [term1015,term1014_correct V h,term126_correct V h]
  exact (h 1015 (.mul 1014 126) gate1015).symm
def term1016 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 114
private theorem gate1016 : checkedNodeGate 1016 (.constant (114:ℚ)) = true := by decide +kernel
theorem term1016_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1016 realArithmetic V = V 1016 := by
  rw [term1016]
  have hh := h 1016 (.constant (114:ℚ)) gate1016
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1017 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term1016 A v)
private theorem gate1017 : checkedNodeGate 1017 (.inv 1016) = true := by decide +kernel
theorem term1017_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1017 realArithmetic V = V 1017 := by
  rw [term1017,term1016_correct V h]
  exact (h 1017 (.inv 1016) gate1017).symm
def term1018 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1015 A v) (term1017 A v)
private theorem gate1018 : checkedNodeGate 1018 (.mul 1015 1017) = true := by decide +kernel
theorem term1018_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1018 realArithmetic V = V 1018 := by
  rw [term1018,term1015_correct V h,term1017_correct V h]
  exact (h 1018 (.mul 1015 1017) gate1018).symm
def term1019 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1009 A v) (term1018 A v)
private theorem gate1019 : checkedNodeGate 1019 (.add 1009 1018) = true := by decide +kernel
theorem term1019_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1019 realArithmetic V = V 1019 := by
  rw [term1019,term1009_correct V h,term1018_correct V h]
  exact (h 1019 (.add 1009 1018) gate1019).symm
def term1020 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3600
private theorem gate1020 : checkedNodeGate 1020 (.constant (3600:ℚ)) = true := by decide +kernel
theorem term1020_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1020 realArithmetic V = V 1020 := by
  rw [term1020]
  have hh := h 1020 (.constant (3600:ℚ)) gate1020
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1021 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term1020 A v)
private theorem gate1021 : checkedNodeGate 1021 (.mul 419 1020) = true := by decide +kernel
theorem term1021_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1021 realArithmetic V = V 1021 := by
  rw [term1021,term419_correct V h,term1020_correct V h]
  exact (h 1021 (.mul 419 1020) gate1021).symm
def term1022 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1021 A v) (term419 A v)
private theorem gate1022 : checkedNodeGate 1022 (.mul 1021 419) = true := by decide +kernel
theorem term1022_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1022 realArithmetic V = V 1022 := by
  rw [term1022,term1021_correct V h,term419_correct V h]
  exact (h 1022 (.mul 1021 419) gate1022).symm
def term1023 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term423 A v)
private theorem gate1023 : checkedNodeGate 1023 (.mul 423 423) = true := by decide +kernel
theorem term1023_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1023 realArithmetic V = V 1023 := by
  rw [term1023,term423_correct V h]
  exact (h 1023 (.mul 423 423) gate1023).symm
def term1024 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1022 A v) (term1023 A v)
private theorem gate1024 : checkedNodeGate 1024 (.add 1022 1023) = true := by decide +kernel
theorem term1024_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1024 realArithmetic V = V 1024 := by
  rw [term1024,term1022_correct V h,term1023_correct V h]
  exact (h 1024 (.add 1022 1023) gate1024).symm
def term1025 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1024 A v) (term95 A v)
private theorem gate1025 : checkedNodeGate 1025 (.mul 1024 95) = true := by decide +kernel
theorem term1025_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1025 realArithmetic V = V 1025 := by
  rw [term1025,term1024_correct V h,term95_correct V h]
  exact (h 1025 (.mul 1024 95) gate1025).symm
def term1026 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term940 A v)
private theorem gate1026 : checkedNodeGate 1026 (.inv 940) = true := by decide +kernel
theorem term1026_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1026 realArithmetic V = V 1026 := by
  rw [term1026,term940_correct V h]
  exact (h 1026 (.inv 940) gate1026).symm
def term1027 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1025 A v) (term1026 A v)
private theorem gate1027 : checkedNodeGate 1027 (.mul 1025 1026) = true := by decide +kernel
theorem term1027_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1027 realArithmetic V = V 1027 := by
  rw [term1027,term1025_correct V h,term1026_correct V h]
  exact (h 1027 (.mul 1025 1026) gate1027).symm
def term1028 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1019 A v) (term1027 A v)
private theorem gate1028 : checkedNodeGate 1028 (.add 1019 1027) = true := by decide +kernel
theorem term1028_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1028 realArithmetic V = V 1028 := by
  rw [term1028,term1019_correct V h,term1027_correct V h]
  exact (h 1028 (.add 1019 1027) gate1028).symm
end Smale7.C07
