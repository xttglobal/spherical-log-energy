/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations768
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term901 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term899 A v) (term900 A v)
private theorem gate901 : checkedNodeGate 901 (.add 899 900) = true := by decide +kernel
theorem term901_correct (V : ℕ → ℝ) (h : NodeEquations V) : term901 realArithmetic V = V 901 := by
  rw [term901,term899_correct V h,term900_correct V h]
  exact (h 901 (.add 899 900) gate901).symm
def term902 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term901 A v) (term126 A v)
private theorem gate902 : checkedNodeGate 902 (.mul 901 126) = true := by decide +kernel
theorem term902_correct (V : ℕ → ℝ) (h : NodeEquations V) : term902 realArithmetic V = V 902 := by
  rw [term902,term901_correct V h,term126_correct V h]
  exact (h 902 (.mul 901 126) gate902).symm
def term903 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term902 A v) (term782 A v)
private theorem gate903 : checkedNodeGate 903 (.mul 902 782) = true := by decide +kernel
theorem term903_correct (V : ℕ → ℝ) (h : NodeEquations V) : term903 realArithmetic V = V 903 := by
  rw [term903,term902_correct V h,term782_correct V h]
  exact (h 903 (.mul 902 782) gate903).symm
def term904 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term896 A v) (term903 A v)
private theorem gate904 : checkedNodeGate 904 (.add 896 903) = true := by decide +kernel
theorem term904_correct (V : ℕ → ℝ) (h : NodeEquations V) : term904 realArithmetic V = V 904 := by
  rw [term904,term896_correct V h,term903_correct V h]
  exact (h 904 (.add 896 903) gate904).symm
def term905 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1944
private theorem gate905 : checkedNodeGate 905 (.constant (1944:ℚ)) = true := by decide +kernel
theorem term905_correct (V : ℕ → ℝ) (h : NodeEquations V) : term905 realArithmetic V = V 905 := by
  rw [term905]
  have hh := h 905 (.constant (1944:ℚ)) gate905
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term906 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term905 A v)
private theorem gate906 : checkedNodeGate 906 (.mul 403 905) = true := by decide +kernel
theorem term906_correct (V : ℕ → ℝ) (h : NodeEquations V) : term906 realArithmetic V = V 906 := by
  rw [term906,term403_correct V h,term905_correct V h]
  exact (h 906 (.mul 403 905) gate906).symm
def term907 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term906 A v) (term355 A v)
private theorem gate907 : checkedNodeGate 907 (.mul 906 355) = true := by decide +kernel
theorem term907_correct (V : ℕ → ℝ) (h : NodeEquations V) : term907 realArithmetic V = V 907 := by
  rw [term907,term906_correct V h,term355_correct V h]
  exact (h 907 (.mul 906 355) gate907).symm
def term908 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term359 A v)
private theorem gate908 : checkedNodeGate 908 (.mul 407 359) = true := by decide +kernel
theorem term908_correct (V : ℕ → ℝ) (h : NodeEquations V) : term908 realArithmetic V = V 908 := by
  rw [term908,term407_correct V h,term359_correct V h]
  exact (h 908 (.mul 407 359) gate908).symm
def term909 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term907 A v) (term908 A v)
private theorem gate909 : checkedNodeGate 909 (.add 907 908) = true := by decide +kernel
theorem term909_correct (V : ℕ → ℝ) (h : NodeEquations V) : term909 realArithmetic V = V 909 := by
  rw [term909,term907_correct V h,term908_correct V h]
  exact (h 909 (.add 907 908) gate909).symm
def term910 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term909 A v) (term126 A v)
private theorem gate910 : checkedNodeGate 910 (.mul 909 126) = true := by decide +kernel
theorem term910_correct (V : ℕ → ℝ) (h : NodeEquations V) : term910 realArithmetic V = V 910 := by
  rw [term910,term909_correct V h,term126_correct V h]
  exact (h 910 (.mul 909 126) gate910).symm
def term911 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term910 A v) (term847 A v)
private theorem gate911 : checkedNodeGate 911 (.mul 910 847) = true := by decide +kernel
theorem term911_correct (V : ℕ → ℝ) (h : NodeEquations V) : term911 realArithmetic V = V 911 := by
  rw [term911,term910_correct V h,term847_correct V h]
  exact (h 911 (.mul 910 847) gate911).symm
def term912 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term904 A v) (term911 A v)
private theorem gate912 : checkedNodeGate 912 (.add 904 911) = true := by decide +kernel
theorem term912_correct (V : ℕ → ℝ) (h : NodeEquations V) : term912 realArithmetic V = V 912 := by
  rw [term912,term904_correct V h,term911_correct V h]
  exact (h 912 (.add 904 911) gate912).symm
def term913 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2268
private theorem gate913 : checkedNodeGate 913 (.constant (2268:ℚ)) = true := by decide +kernel
theorem term913_correct (V : ℕ → ℝ) (h : NodeEquations V) : term913 realArithmetic V = V 913 := by
  rw [term913]
  have hh := h 913 (.constant (2268:ℚ)) gate913
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term914 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term913 A v)
private theorem gate914 : checkedNodeGate 914 (.mul 403 913) = true := by decide +kernel
theorem term914_correct (V : ℕ → ℝ) (h : NodeEquations V) : term914 realArithmetic V = V 914 := by
  rw [term914,term403_correct V h,term913_correct V h]
  exact (h 914 (.mul 403 913) gate914).symm
def term915 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term914 A v) (term371 A v)
private theorem gate915 : checkedNodeGate 915 (.mul 914 371) = true := by decide +kernel
theorem term915_correct (V : ℕ → ℝ) (h : NodeEquations V) : term915 realArithmetic V = V 915 := by
  rw [term915,term914_correct V h,term371_correct V h]
  exact (h 915 (.mul 914 371) gate915).symm
def term916 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term375 A v)
private theorem gate916 : checkedNodeGate 916 (.mul 407 375) = true := by decide +kernel
theorem term916_correct (V : ℕ → ℝ) (h : NodeEquations V) : term916 realArithmetic V = V 916 := by
  rw [term916,term407_correct V h,term375_correct V h]
  exact (h 916 (.mul 407 375) gate916).symm
def term917 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term915 A v) (term916 A v)
private theorem gate917 : checkedNodeGate 917 (.add 915 916) = true := by decide +kernel
theorem term917_correct (V : ℕ → ℝ) (h : NodeEquations V) : term917 realArithmetic V = V 917 := by
  rw [term917,term915_correct V h,term916_correct V h]
  exact (h 917 (.add 915 916) gate917).symm
def term918 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term917 A v) (term126 A v)
private theorem gate918 : checkedNodeGate 918 (.mul 917 126) = true := by decide +kernel
theorem term918_correct (V : ℕ → ℝ) (h : NodeEquations V) : term918 realArithmetic V = V 918 := by
  rw [term918,term917_correct V h,term126_correct V h]
  exact (h 918 (.mul 917 126) gate918).symm
def term919 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term918 A v) (term856 A v)
private theorem gate919 : checkedNodeGate 919 (.mul 918 856) = true := by decide +kernel
theorem term919_correct (V : ℕ → ℝ) (h : NodeEquations V) : term919 realArithmetic V = V 919 := by
  rw [term919,term918_correct V h,term856_correct V h]
  exact (h 919 (.mul 918 856) gate919).symm
def term920 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term912 A v) (term919 A v)
private theorem gate920 : checkedNodeGate 920 (.add 912 919) = true := by decide +kernel
theorem term920_correct (V : ℕ → ℝ) (h : NodeEquations V) : term920 realArithmetic V = V 920 := by
  rw [term920,term912_correct V h,term919_correct V h]
  exact (h 920 (.add 912 919) gate920).symm
def term921 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2592
private theorem gate921 : checkedNodeGate 921 (.constant (2592:ℚ)) = true := by decide +kernel
theorem term921_correct (V : ℕ → ℝ) (h : NodeEquations V) : term921 realArithmetic V = V 921 := by
  rw [term921]
  have hh := h 921 (.constant (2592:ℚ)) gate921
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term922 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term921 A v)
private theorem gate922 : checkedNodeGate 922 (.mul 403 921) = true := by decide +kernel
theorem term922_correct (V : ℕ → ℝ) (h : NodeEquations V) : term922 realArithmetic V = V 922 := by
  rw [term922,term403_correct V h,term921_correct V h]
  exact (h 922 (.mul 403 921) gate922).symm
def term923 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term922 A v) (term387 A v)
private theorem gate923 : checkedNodeGate 923 (.mul 922 387) = true := by decide +kernel
theorem term923_correct (V : ℕ → ℝ) (h : NodeEquations V) : term923 realArithmetic V = V 923 := by
  rw [term923,term922_correct V h,term387_correct V h]
  exact (h 923 (.mul 922 387) gate923).symm
def term924 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term391 A v)
private theorem gate924 : checkedNodeGate 924 (.mul 407 391) = true := by decide +kernel
theorem term924_correct (V : ℕ → ℝ) (h : NodeEquations V) : term924 realArithmetic V = V 924 := by
  rw [term924,term407_correct V h,term391_correct V h]
  exact (h 924 (.mul 407 391) gate924).symm
def term925 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term923 A v) (term924 A v)
private theorem gate925 : checkedNodeGate 925 (.add 923 924) = true := by decide +kernel
theorem term925_correct (V : ℕ → ℝ) (h : NodeEquations V) : term925 realArithmetic V = V 925 := by
  rw [term925,term923_correct V h,term924_correct V h]
  exact (h 925 (.add 923 924) gate925).symm
def term926 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term925 A v) (term126 A v)
private theorem gate926 : checkedNodeGate 926 (.mul 925 126) = true := by decide +kernel
theorem term926_correct (V : ℕ → ℝ) (h : NodeEquations V) : term926 realArithmetic V = V 926 := by
  rw [term926,term925_correct V h,term126_correct V h]
  exact (h 926 (.mul 925 126) gate926).symm
def term927 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 102
private theorem gate927 : checkedNodeGate 927 (.constant (102:ℚ)) = true := by decide +kernel
theorem term927_correct (V : ℕ → ℝ) (h : NodeEquations V) : term927 realArithmetic V = V 927 := by
  rw [term927]
  have hh := h 927 (.constant (102:ℚ)) gate927
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term928 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term927 A v)
private theorem gate928 : checkedNodeGate 928 (.inv 927) = true := by decide +kernel
theorem term928_correct (V : ℕ → ℝ) (h : NodeEquations V) : term928 realArithmetic V = V 928 := by
  rw [term928,term927_correct V h]
  exact (h 928 (.inv 927) gate928).symm
def term929 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term926 A v) (term928 A v)
private theorem gate929 : checkedNodeGate 929 (.mul 926 928) = true := by decide +kernel
theorem term929_correct (V : ℕ → ℝ) (h : NodeEquations V) : term929 realArithmetic V = V 929 := by
  rw [term929,term926_correct V h,term928_correct V h]
  exact (h 929 (.mul 926 928) gate929).symm
def term930 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term920 A v) (term929 A v)
private theorem gate930 : checkedNodeGate 930 (.add 920 929) = true := by decide +kernel
theorem term930_correct (V : ℕ → ℝ) (h : NodeEquations V) : term930 realArithmetic V = V 930 := by
  rw [term930,term920_correct V h,term929_correct V h]
  exact (h 930 (.add 920 929) gate930).symm
def term931 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2916
private theorem gate931 : checkedNodeGate 931 (.constant (2916:ℚ)) = true := by decide +kernel
theorem term931_correct (V : ℕ → ℝ) (h : NodeEquations V) : term931 realArithmetic V = V 931 := by
  rw [term931]
  have hh := h 931 (.constant (2916:ℚ)) gate931
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term932 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term931 A v)
private theorem gate932 : checkedNodeGate 932 (.mul 403 931) = true := by decide +kernel
theorem term932_correct (V : ℕ → ℝ) (h : NodeEquations V) : term932 realArithmetic V = V 932 := by
  rw [term932,term403_correct V h,term931_correct V h]
  exact (h 932 (.mul 403 931) gate932).symm
def term933 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term932 A v) (term403 A v)
private theorem gate933 : checkedNodeGate 933 (.mul 932 403) = true := by decide +kernel
theorem term933_correct (V : ℕ → ℝ) (h : NodeEquations V) : term933 realArithmetic V = V 933 := by
  rw [term933,term932_correct V h,term403_correct V h]
  exact (h 933 (.mul 932 403) gate933).symm
def term934 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term407 A v)
private theorem gate934 : checkedNodeGate 934 (.mul 407 407) = true := by decide +kernel
theorem term934_correct (V : ℕ → ℝ) (h : NodeEquations V) : term934 realArithmetic V = V 934 := by
  rw [term934,term407_correct V h]
  exact (h 934 (.mul 407 407) gate934).symm
def term935 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term933 A v) (term934 A v)
private theorem gate935 : checkedNodeGate 935 (.add 933 934) = true := by decide +kernel
theorem term935_correct (V : ℕ → ℝ) (h : NodeEquations V) : term935 realArithmetic V = V 935 := by
  rw [term935,term933_correct V h,term934_correct V h]
  exact (h 935 (.add 933 934) gate935).symm
def term936 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term935 A v) (term95 A v)
private theorem gate936 : checkedNodeGate 936 (.mul 935 95) = true := by decide +kernel
theorem term936_correct (V : ℕ → ℝ) (h : NodeEquations V) : term936 realArithmetic V = V 936 := by
  rw [term936,term935_correct V h,term95_correct V h]
  exact (h 936 (.mul 935 95) gate936).symm
def term937 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term540 A v)
private theorem gate937 : checkedNodeGate 937 (.inv 540) = true := by decide +kernel
theorem term937_correct (V : ℕ → ℝ) (h : NodeEquations V) : term937 realArithmetic V = V 937 := by
  rw [term937,term540_correct V h]
  exact (h 937 (.inv 540) gate937).symm
def term938 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term936 A v) (term937 A v)
private theorem gate938 : checkedNodeGate 938 (.mul 936 937) = true := by decide +kernel
theorem term938_correct (V : ℕ → ℝ) (h : NodeEquations V) : term938 realArithmetic V = V 938 := by
  rw [term938,term936_correct V h,term937_correct V h]
  exact (h 938 (.mul 936 937) gate938).symm
def term939 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term930 A v) (term938 A v)
private theorem gate939 : checkedNodeGate 939 (.add 930 938) = true := by decide +kernel
theorem term939_correct (V : ℕ → ℝ) (h : NodeEquations V) : term939 realArithmetic V = V 939 := by
  rw [term939,term930_correct V h,term938_correct V h]
  exact (h 939 (.add 930 938) gate939).symm
def term940 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 120
private theorem gate940 : checkedNodeGate 940 (.constant (120:ℚ)) = true := by decide +kernel
theorem term940_correct (V : ℕ → ℝ) (h : NodeEquations V) : term940 realArithmetic V = V 940 := by
  rw [term940]
  have hh := h 940 (.constant (120:ℚ)) gate940
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term941 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term940 A v)
private theorem gate941 : checkedNodeGate 941 (.mul 419 940) = true := by decide +kernel
theorem term941_correct (V : ℕ → ℝ) (h : NodeEquations V) : term941 realArithmetic V = V 941 := by
  rw [term941,term419_correct V h,term940_correct V h]
  exact (h 941 (.mul 419 940) gate941).symm
def term942 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term941 A v) (term467 A v)
private theorem gate942 : checkedNodeGate 942 (.mul 941 467) = true := by decide +kernel
theorem term942_correct (V : ℕ → ℝ) (h : NodeEquations V) : term942 realArithmetic V = V 942 := by
  rw [term942,term941_correct V h,term467_correct V h]
  exact (h 942 (.mul 941 467) gate942).symm
def term943 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term480 A v)
private theorem gate943 : checkedNodeGate 943 (.mul 423 480) = true := by decide +kernel
theorem term943_correct (V : ℕ → ℝ) (h : NodeEquations V) : term943 realArithmetic V = V 943 := by
  rw [term943,term423_correct V h,term480_correct V h]
  exact (h 943 (.mul 423 480) gate943).symm
def term944 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term942 A v) (term943 A v)
private theorem gate944 : checkedNodeGate 944 (.add 942 943) = true := by decide +kernel
theorem term944_correct (V : ℕ → ℝ) (h : NodeEquations V) : term944 realArithmetic V = V 944 := by
  rw [term944,term942_correct V h,term943_correct V h]
  exact (h 944 (.add 942 943) gate944).symm
def term945 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term944 A v) (term126 A v)
private theorem gate945 : checkedNodeGate 945 (.mul 944 126) = true := by decide +kernel
theorem term945_correct (V : ℕ → ℝ) (h : NodeEquations V) : term945 realArithmetic V = V 945 := by
  rw [term945,term944_correct V h,term126_correct V h]
  exact (h 945 (.mul 944 126) gate945).symm
def term946 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 62
private theorem gate946 : checkedNodeGate 946 (.constant (62:ℚ)) = true := by decide +kernel
theorem term946_correct (V : ℕ → ℝ) (h : NodeEquations V) : term946 realArithmetic V = V 946 := by
  rw [term946]
  have hh := h 946 (.constant (62:ℚ)) gate946
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term947 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term946 A v)
private theorem gate947 : checkedNodeGate 947 (.inv 946) = true := by decide +kernel
theorem term947_correct (V : ℕ → ℝ) (h : NodeEquations V) : term947 realArithmetic V = V 947 := by
  rw [term947,term946_correct V h]
  exact (h 947 (.inv 946) gate947).symm
def term948 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term945 A v) (term947 A v)
private theorem gate948 : checkedNodeGate 948 (.mul 945 947) = true := by decide +kernel
theorem term948_correct (V : ℕ → ℝ) (h : NodeEquations V) : term948 realArithmetic V = V 948 := by
  rw [term948,term945_correct V h,term947_correct V h]
  exact (h 948 (.mul 945 947) gate948).symm
def term949 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term939 A v) (term948 A v)
private theorem gate949 : checkedNodeGate 949 (.add 939 948) = true := by decide +kernel
theorem term949_correct (V : ℕ → ℝ) (h : NodeEquations V) : term949 realArithmetic V = V 949 := by
  rw [term949,term939_correct V h,term948_correct V h]
  exact (h 949 (.add 939 948) gate949).symm
def term950 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term625 A v)
private theorem gate950 : checkedNodeGate 950 (.mul 419 625) = true := by decide +kernel
theorem term950_correct (V : ℕ → ℝ) (h : NodeEquations V) : term950 realArithmetic V = V 950 := by
  rw [term950,term419_correct V h,term625_correct V h]
  exact (h 950 (.mul 419 625) gate950).symm
def term951 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term950 A v) (term275 A v)
private theorem gate951 : checkedNodeGate 951 (.mul 950 275) = true := by decide +kernel
theorem term951_correct (V : ℕ → ℝ) (h : NodeEquations V) : term951 realArithmetic V = V 951 := by
  rw [term951,term950_correct V h,term275_correct V h]
  exact (h 951 (.mul 950 275) gate951).symm
def term952 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term279 A v)
private theorem gate952 : checkedNodeGate 952 (.mul 423 279) = true := by decide +kernel
theorem term952_correct (V : ℕ → ℝ) (h : NodeEquations V) : term952 realArithmetic V = V 952 := by
  rw [term952,term423_correct V h,term279_correct V h]
  exact (h 952 (.mul 423 279) gate952).symm
def term953 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term951 A v) (term952 A v)
private theorem gate953 : checkedNodeGate 953 (.add 951 952) = true := by decide +kernel
theorem term953_correct (V : ℕ → ℝ) (h : NodeEquations V) : term953 realArithmetic V = V 953 := by
  rw [term953,term951_correct V h,term952_correct V h]
  exact (h 953 (.add 951 952) gate953).symm
def term954 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term953 A v) (term126 A v)
private theorem gate954 : checkedNodeGate 954 (.mul 953 126) = true := by decide +kernel
theorem term954_correct (V : ℕ → ℝ) (h : NodeEquations V) : term954 realArithmetic V = V 954 := by
  rw [term954,term953_correct V h,term126_correct V h]
  exact (h 954 (.mul 953 126) gate954).symm
def term955 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term954 A v) (term704 A v)
private theorem gate955 : checkedNodeGate 955 (.mul 954 704) = true := by decide +kernel
theorem term955_correct (V : ℕ → ℝ) (h : NodeEquations V) : term955 realArithmetic V = V 955 := by
  rw [term955,term954_correct V h,term704_correct V h]
  exact (h 955 (.mul 954 704) gate955).symm
def term956 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term949 A v) (term955 A v)
private theorem gate956 : checkedNodeGate 956 (.add 949 955) = true := by decide +kernel
theorem term956_correct (V : ℕ → ℝ) (h : NodeEquations V) : term956 realArithmetic V = V 956 := by
  rw [term956,term949_correct V h,term955_correct V h]
  exact (h 956 (.add 949 955) gate956).symm
def term957 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term641 A v)
private theorem gate957 : checkedNodeGate 957 (.mul 419 641) = true := by decide +kernel
theorem term957_correct (V : ℕ → ℝ) (h : NodeEquations V) : term957 realArithmetic V = V 957 := by
  rw [term957,term419_correct V h,term641_correct V h]
  exact (h 957 (.mul 419 641) gate957).symm
def term958 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term957 A v) (term292 A v)
private theorem gate958 : checkedNodeGate 958 (.mul 957 292) = true := by decide +kernel
theorem term958_correct (V : ℕ → ℝ) (h : NodeEquations V) : term958 realArithmetic V = V 958 := by
  rw [term958,term957_correct V h,term292_correct V h]
  exact (h 958 (.mul 957 292) gate958).symm
def term959 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term423 A v) (term295 A v)
private theorem gate959 : checkedNodeGate 959 (.mul 423 295) = true := by decide +kernel
theorem term959_correct (V : ℕ → ℝ) (h : NodeEquations V) : term959 realArithmetic V = V 959 := by
  rw [term959,term423_correct V h,term295_correct V h]
  exact (h 959 (.mul 423 295) gate959).symm
def term960 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term958 A v) (term959 A v)
private theorem gate960 : checkedNodeGate 960 (.add 958 959) = true := by decide +kernel
theorem term960_correct (V : ℕ → ℝ) (h : NodeEquations V) : term960 realArithmetic V = V 960 := by
  rw [term960,term958_correct V h,term959_correct V h]
  exact (h 960 (.add 958 959) gate960).symm
def term961 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term960 A v) (term126 A v)
private theorem gate961 : checkedNodeGate 961 (.mul 960 126) = true := by decide +kernel
theorem term961_correct (V : ℕ → ℝ) (h : NodeEquations V) : term961 realArithmetic V = V 961 := by
  rw [term961,term960_correct V h,term126_correct V h]
  exact (h 961 (.mul 960 126) gate961).symm
def term962 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term961 A v) (term713 A v)
private theorem gate962 : checkedNodeGate 962 (.mul 961 713) = true := by decide +kernel
theorem term962_correct (V : ℕ → ℝ) (h : NodeEquations V) : term962 realArithmetic V = V 962 := by
  rw [term962,term961_correct V h,term713_correct V h]
  exact (h 962 (.mul 961 713) gate962).symm
def term963 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term956 A v) (term962 A v)
private theorem gate963 : checkedNodeGate 963 (.add 956 962) = true := by decide +kernel
theorem term963_correct (V : ℕ → ℝ) (h : NodeEquations V) : term963 realArithmetic V = V 963 := by
  rw [term963,term956_correct V h,term962_correct V h]
  exact (h 963 (.add 956 962) gate963).symm
def term964 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term698 A v)
private theorem gate964 : checkedNodeGate 964 (.mul 419 698) = true := by decide +kernel
theorem term964_correct (V : ℕ → ℝ) (h : NodeEquations V) : term964 realArithmetic V = V 964 := by
  rw [term964,term419_correct V h,term698_correct V h]
  exact (h 964 (.mul 419 698) gate964).symm
end Smale7.C07
