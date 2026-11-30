/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations704
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term837 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term836 A v) (term126 A v)
private theorem gate837 : checkedNodeGate 837 (.mul 836 126) = true := by decide +kernel
theorem term837_correct (V : ℕ → ℝ) (h : NodeEquations V) : term837 realArithmetic V = V 837 := by
  rw [term837,term836_correct V h,term126_correct V h]
  exact (h 837 (.mul 836 126) gate837).symm
def term838 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term837 A v) (term782 A v)
private theorem gate838 : checkedNodeGate 838 (.mul 837 782) = true := by decide +kernel
theorem term838_correct (V : ℕ → ℝ) (h : NodeEquations V) : term838 realArithmetic V = V 838 := by
  rw [term838,term837_correct V h,term782_correct V h]
  exact (h 838 (.mul 837 782) gate838).symm
def term839 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term831 A v) (term838 A v)
private theorem gate839 : checkedNodeGate 839 (.add 831 838) = true := by decide +kernel
theorem term839_correct (V : ℕ → ℝ) (h : NodeEquations V) : term839 realArithmetic V = V 839 := by
  rw [term839,term831_correct V h,term838_correct V h]
  exact (h 839 (.add 831 838) gate839).symm
def term840 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2016
private theorem gate840 : checkedNodeGate 840 (.constant (2016:ℚ)) = true := by decide +kernel
theorem term840_correct (V : ℕ → ℝ) (h : NodeEquations V) : term840 realArithmetic V = V 840 := by
  rw [term840]
  have hh := h 840 (.constant (2016:ℚ)) gate840
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term841 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term840 A v)
private theorem gate841 : checkedNodeGate 841 (.mul 387 840) = true := by decide +kernel
theorem term841_correct (V : ℕ → ℝ) (h : NodeEquations V) : term841 realArithmetic V = V 841 := by
  rw [term841,term387_correct V h,term840_correct V h]
  exact (h 841 (.mul 387 840) gate841).symm
def term842 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term841 A v) (term371 A v)
private theorem gate842 : checkedNodeGate 842 (.mul 841 371) = true := by decide +kernel
theorem term842_correct (V : ℕ → ℝ) (h : NodeEquations V) : term842 realArithmetic V = V 842 := by
  rw [term842,term841_correct V h,term371_correct V h]
  exact (h 842 (.mul 841 371) gate842).symm
def term843 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term375 A v)
private theorem gate843 : checkedNodeGate 843 (.mul 391 375) = true := by decide +kernel
theorem term843_correct (V : ℕ → ℝ) (h : NodeEquations V) : term843 realArithmetic V = V 843 := by
  rw [term843,term391_correct V h,term375_correct V h]
  exact (h 843 (.mul 391 375) gate843).symm
def term844 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term842 A v) (term843 A v)
private theorem gate844 : checkedNodeGate 844 (.add 842 843) = true := by decide +kernel
theorem term844_correct (V : ℕ → ℝ) (h : NodeEquations V) : term844 realArithmetic V = V 844 := by
  rw [term844,term842_correct V h,term843_correct V h]
  exact (h 844 (.add 842 843) gate844).symm
def term845 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term844 A v) (term126 A v)
private theorem gate845 : checkedNodeGate 845 (.mul 844 126) = true := by decide +kernel
theorem term845_correct (V : ℕ → ℝ) (h : NodeEquations V) : term845 realArithmetic V = V 845 := by
  rw [term845,term844_correct V h,term126_correct V h]
  exact (h 845 (.mul 844 126) gate845).symm
def term846 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 90
private theorem gate846 : checkedNodeGate 846 (.constant (90:ℚ)) = true := by decide +kernel
theorem term846_correct (V : ℕ → ℝ) (h : NodeEquations V) : term846 realArithmetic V = V 846 := by
  rw [term846]
  have hh := h 846 (.constant (90:ℚ)) gate846
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term847 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term846 A v)
private theorem gate847 : checkedNodeGate 847 (.inv 846) = true := by decide +kernel
theorem term847_correct (V : ℕ → ℝ) (h : NodeEquations V) : term847 realArithmetic V = V 847 := by
  rw [term847,term846_correct V h]
  exact (h 847 (.inv 846) gate847).symm
def term848 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term845 A v) (term847 A v)
private theorem gate848 : checkedNodeGate 848 (.mul 845 847) = true := by decide +kernel
theorem term848_correct (V : ℕ → ℝ) (h : NodeEquations V) : term848 realArithmetic V = V 848 := by
  rw [term848,term845_correct V h,term847_correct V h]
  exact (h 848 (.mul 845 847) gate848).symm
def term849 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term839 A v) (term848 A v)
private theorem gate849 : checkedNodeGate 849 (.add 839 848) = true := by decide +kernel
theorem term849_correct (V : ℕ → ℝ) (h : NodeEquations V) : term849 realArithmetic V = V 849 := by
  rw [term849,term839_correct V h,term848_correct V h]
  exact (h 849 (.add 839 848) gate849).symm
def term850 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 2304
private theorem gate850 : checkedNodeGate 850 (.constant (2304:ℚ)) = true := by decide +kernel
theorem term850_correct (V : ℕ → ℝ) (h : NodeEquations V) : term850 realArithmetic V = V 850 := by
  rw [term850]
  have hh := h 850 (.constant (2304:ℚ)) gate850
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term851 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term850 A v)
private theorem gate851 : checkedNodeGate 851 (.mul 387 850) = true := by decide +kernel
theorem term851_correct (V : ℕ → ℝ) (h : NodeEquations V) : term851 realArithmetic V = V 851 := by
  rw [term851,term387_correct V h,term850_correct V h]
  exact (h 851 (.mul 387 850) gate851).symm
def term852 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term851 A v) (term387 A v)
private theorem gate852 : checkedNodeGate 852 (.mul 851 387) = true := by decide +kernel
theorem term852_correct (V : ℕ → ℝ) (h : NodeEquations V) : term852 realArithmetic V = V 852 := by
  rw [term852,term851_correct V h,term387_correct V h]
  exact (h 852 (.mul 851 387) gate852).symm
def term853 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term391 A v)
private theorem gate853 : checkedNodeGate 853 (.mul 391 391) = true := by decide +kernel
theorem term853_correct (V : ℕ → ℝ) (h : NodeEquations V) : term853 realArithmetic V = V 853 := by
  rw [term853,term391_correct V h]
  exact (h 853 (.mul 391 391) gate853).symm
def term854 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term852 A v) (term853 A v)
private theorem gate854 : checkedNodeGate 854 (.add 852 853) = true := by decide +kernel
theorem term854_correct (V : ℕ → ℝ) (h : NodeEquations V) : term854 realArithmetic V = V 854 := by
  rw [term854,term852_correct V h,term853_correct V h]
  exact (h 854 (.add 852 853) gate854).symm
def term855 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term854 A v) (term95 A v)
private theorem gate855 : checkedNodeGate 855 (.mul 854 95) = true := by decide +kernel
theorem term855_correct (V : ℕ → ℝ) (h : NodeEquations V) : term855 realArithmetic V = V 855 := by
  rw [term855,term854_correct V h,term95_correct V h]
  exact (h 855 (.mul 854 95) gate855).symm
def term856 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term785 A v)
private theorem gate856 : checkedNodeGate 856 (.inv 785) = true := by decide +kernel
theorem term856_correct (V : ℕ → ℝ) (h : NodeEquations V) : term856 realArithmetic V = V 856 := by
  rw [term856,term785_correct V h]
  exact (h 856 (.inv 785) gate856).symm
def term857 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term855 A v) (term856 A v)
private theorem gate857 : checkedNodeGate 857 (.mul 855 856) = true := by decide +kernel
theorem term857_correct (V : ℕ → ℝ) (h : NodeEquations V) : term857 realArithmetic V = V 857 := by
  rw [term857,term855_correct V h,term856_correct V h]
  exact (h 857 (.mul 855 856) gate857).symm
def term858 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term849 A v) (term857 A v)
private theorem gate858 : checkedNodeGate 858 (.add 849 857) = true := by decide +kernel
theorem term858_correct (V : ℕ → ℝ) (h : NodeEquations V) : term858 realArithmetic V = V 858 := by
  rw [term858,term849_correct V h,term857_correct V h]
  exact (h 858 (.add 849 857) gate858).symm
def term859 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term540 A v)
private theorem gate859 : checkedNodeGate 859 (.mul 403 540) = true := by decide +kernel
theorem term859_correct (V : ℕ → ℝ) (h : NodeEquations V) : term859 realArithmetic V = V 859 := by
  rw [term859,term403_correct V h,term540_correct V h]
  exact (h 859 (.mul 403 540) gate859).symm
def term860 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term859 A v) (term467 A v)
private theorem gate860 : checkedNodeGate 860 (.mul 859 467) = true := by decide +kernel
theorem term860_correct (V : ℕ → ℝ) (h : NodeEquations V) : term860 realArithmetic V = V 860 := by
  rw [term860,term859_correct V h,term467_correct V h]
  exact (h 860 (.mul 859 467) gate860).symm
def term861 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term480 A v)
private theorem gate861 : checkedNodeGate 861 (.mul 407 480) = true := by decide +kernel
theorem term861_correct (V : ℕ → ℝ) (h : NodeEquations V) : term861 realArithmetic V = V 861 := by
  rw [term861,term407_correct V h,term480_correct V h]
  exact (h 861 (.mul 407 480) gate861).symm
def term862 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term860 A v) (term861 A v)
private theorem gate862 : checkedNodeGate 862 (.add 860 861) = true := by decide +kernel
theorem term862_correct (V : ℕ → ℝ) (h : NodeEquations V) : term862 realArithmetic V = V 862 := by
  rw [term862,term860_correct V h,term861_correct V h]
  exact (h 862 (.add 860 861) gate862).symm
def term863 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term862 A v) (term126 A v)
private theorem gate863 : checkedNodeGate 863 (.mul 862 126) = true := by decide +kernel
theorem term863_correct (V : ℕ → ℝ) (h : NodeEquations V) : term863 realArithmetic V = V 863 := by
  rw [term863,term862_correct V h,term126_correct V h]
  exact (h 863 (.mul 862 126) gate863).symm
def term864 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 56
private theorem gate864 : checkedNodeGate 864 (.constant (56:ℚ)) = true := by decide +kernel
theorem term864_correct (V : ℕ → ℝ) (h : NodeEquations V) : term864 realArithmetic V = V 864 := by
  rw [term864]
  have hh := h 864 (.constant (56:ℚ)) gate864
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term865 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term864 A v)
private theorem gate865 : checkedNodeGate 865 (.inv 864) = true := by decide +kernel
theorem term865_correct (V : ℕ → ℝ) (h : NodeEquations V) : term865 realArithmetic V = V 865 := by
  rw [term865,term864_correct V h]
  exact (h 865 (.inv 864) gate865).symm
def term866 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term863 A v) (term865 A v)
private theorem gate866 : checkedNodeGate 866 (.mul 863 865) = true := by decide +kernel
theorem term866_correct (V : ℕ → ℝ) (h : NodeEquations V) : term866 realArithmetic V = V 866 := by
  rw [term866,term863_correct V h,term865_correct V h]
  exact (h 866 (.mul 863 865) gate866).symm
def term867 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term858 A v) (term866 A v)
private theorem gate867 : checkedNodeGate 867 (.add 858 866) = true := by decide +kernel
theorem term867_correct (V : ℕ → ℝ) (h : NodeEquations V) : term867 realArithmetic V = V 867 := by
  rw [term867,term858_correct V h,term866_correct V h]
  exact (h 867 (.add 858 866) gate867).symm
def term868 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term557 A v)
private theorem gate868 : checkedNodeGate 868 (.mul 403 557) = true := by decide +kernel
theorem term868_correct (V : ℕ → ℝ) (h : NodeEquations V) : term868 realArithmetic V = V 868 := by
  rw [term868,term403_correct V h,term557_correct V h]
  exact (h 868 (.mul 403 557) gate868).symm
def term869 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term868 A v) (term275 A v)
private theorem gate869 : checkedNodeGate 869 (.mul 868 275) = true := by decide +kernel
theorem term869_correct (V : ℕ → ℝ) (h : NodeEquations V) : term869 realArithmetic V = V 869 := by
  rw [term869,term868_correct V h,term275_correct V h]
  exact (h 869 (.mul 868 275) gate869).symm
def term870 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term279 A v)
private theorem gate870 : checkedNodeGate 870 (.mul 407 279) = true := by decide +kernel
theorem term870_correct (V : ℕ → ℝ) (h : NodeEquations V) : term870 realArithmetic V = V 870 := by
  rw [term870,term407_correct V h,term279_correct V h]
  exact (h 870 (.mul 407 279) gate870).symm
def term871 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term869 A v) (term870 A v)
private theorem gate871 : checkedNodeGate 871 (.add 869 870) = true := by decide +kernel
theorem term871_correct (V : ℕ → ℝ) (h : NodeEquations V) : term871 realArithmetic V = V 871 := by
  rw [term871,term869_correct V h,term870_correct V h]
  exact (h 871 (.add 869 870) gate871).symm
def term872 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term871 A v) (term126 A v)
private theorem gate872 : checkedNodeGate 872 (.mul 871 126) = true := by decide +kernel
theorem term872_correct (V : ℕ → ℝ) (h : NodeEquations V) : term872 realArithmetic V = V 872 := by
  rw [term872,term871_correct V h,term126_correct V h]
  exact (h 872 (.mul 871 126) gate872).symm
def term873 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term872 A v) (term656 A v)
private theorem gate873 : checkedNodeGate 873 (.mul 872 656) = true := by decide +kernel
theorem term873_correct (V : ℕ → ℝ) (h : NodeEquations V) : term873 realArithmetic V = V 873 := by
  rw [term873,term872_correct V h,term656_correct V h]
  exact (h 873 (.mul 872 656) gate873).symm
def term874 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term867 A v) (term873 A v)
private theorem gate874 : checkedNodeGate 874 (.add 867 873) = true := by decide +kernel
theorem term874_correct (V : ℕ → ℝ) (h : NodeEquations V) : term874 realArithmetic V = V 874 := by
  rw [term874,term867_correct V h,term873_correct V h]
  exact (h 874 (.add 867 873) gate874).symm
def term875 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term682 A v)
private theorem gate875 : checkedNodeGate 875 (.mul 403 682) = true := by decide +kernel
theorem term875_correct (V : ℕ → ℝ) (h : NodeEquations V) : term875 realArithmetic V = V 875 := by
  rw [term875,term403_correct V h,term682_correct V h]
  exact (h 875 (.mul 403 682) gate875).symm
def term876 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term875 A v) (term292 A v)
private theorem gate876 : checkedNodeGate 876 (.mul 875 292) = true := by decide +kernel
theorem term876_correct (V : ℕ → ℝ) (h : NodeEquations V) : term876 realArithmetic V = V 876 := by
  rw [term876,term875_correct V h,term292_correct V h]
  exact (h 876 (.mul 875 292) gate876).symm
def term877 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term295 A v)
private theorem gate877 : checkedNodeGate 877 (.mul 407 295) = true := by decide +kernel
theorem term877_correct (V : ℕ → ℝ) (h : NodeEquations V) : term877 realArithmetic V = V 877 := by
  rw [term877,term407_correct V h,term295_correct V h]
  exact (h 877 (.mul 407 295) gate877).symm
def term878 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term876 A v) (term877 A v)
private theorem gate878 : checkedNodeGate 878 (.add 876 877) = true := by decide +kernel
theorem term878_correct (V : ℕ → ℝ) (h : NodeEquations V) : term878 realArithmetic V = V 878 := by
  rw [term878,term876_correct V h,term877_correct V h]
  exact (h 878 (.add 876 877) gate878).symm
def term879 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term878 A v) (term126 A v)
private theorem gate879 : checkedNodeGate 879 (.mul 878 126) = true := by decide +kernel
theorem term879_correct (V : ℕ → ℝ) (h : NodeEquations V) : term879 realArithmetic V = V 879 := by
  rw [term879,term878_correct V h,term126_correct V h]
  exact (h 879 (.mul 878 126) gate879).symm
def term880 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term879 A v) (term704 A v)
private theorem gate880 : checkedNodeGate 880 (.mul 879 704) = true := by decide +kernel
theorem term880_correct (V : ℕ → ℝ) (h : NodeEquations V) : term880 realArithmetic V = V 880 := by
  rw [term880,term879_correct V h,term704_correct V h]
  exact (h 880 (.mul 879 704) gate880).symm
def term881 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term874 A v) (term880 A v)
private theorem gate881 : checkedNodeGate 881 (.add 874 880) = true := by decide +kernel
theorem term881_correct (V : ℕ → ℝ) (h : NodeEquations V) : term881 realArithmetic V = V 881 := by
  rw [term881,term874_correct V h,term880_correct V h]
  exact (h 881 (.add 874 880) gate881).symm
def term882 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 972
private theorem gate882 : checkedNodeGate 882 (.constant (972:ℚ)) = true := by decide +kernel
theorem term882_correct (V : ℕ → ℝ) (h : NodeEquations V) : term882 realArithmetic V = V 882 := by
  rw [term882]
  have hh := h 882 (.constant (972:ℚ)) gate882
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term883 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term882 A v)
private theorem gate883 : checkedNodeGate 883 (.mul 403 882) = true := by decide +kernel
theorem term883_correct (V : ℕ → ℝ) (h : NodeEquations V) : term883 realArithmetic V = V 883 := by
  rw [term883,term403_correct V h,term882_correct V h]
  exact (h 883 (.mul 403 882) gate883).symm
def term884 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term883 A v) (term307 A v)
private theorem gate884 : checkedNodeGate 884 (.mul 883 307) = true := by decide +kernel
theorem term884_correct (V : ℕ → ℝ) (h : NodeEquations V) : term884 realArithmetic V = V 884 := by
  rw [term884,term883_correct V h,term307_correct V h]
  exact (h 884 (.mul 883 307) gate884).symm
def term885 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term311 A v)
private theorem gate885 : checkedNodeGate 885 (.mul 407 311) = true := by decide +kernel
theorem term885_correct (V : ℕ → ℝ) (h : NodeEquations V) : term885 realArithmetic V = V 885 := by
  rw [term885,term407_correct V h,term311_correct V h]
  exact (h 885 (.mul 407 311) gate885).symm
def term886 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term884 A v) (term885 A v)
private theorem gate886 : checkedNodeGate 886 (.add 884 885) = true := by decide +kernel
theorem term886_correct (V : ℕ → ℝ) (h : NodeEquations V) : term886 realArithmetic V = V 886 := by
  rw [term886,term884_correct V h,term885_correct V h]
  exact (h 886 (.add 884 885) gate886).symm
def term887 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term886 A v) (term126 A v)
private theorem gate887 : checkedNodeGate 887 (.mul 886 126) = true := by decide +kernel
theorem term887_correct (V : ℕ → ℝ) (h : NodeEquations V) : term887 realArithmetic V = V 887 := by
  rw [term887,term886_correct V h,term126_correct V h]
  exact (h 887 (.mul 886 126) gate887).symm
def term888 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term887 A v) (term713 A v)
private theorem gate888 : checkedNodeGate 888 (.mul 887 713) = true := by decide +kernel
theorem term888_correct (V : ℕ → ℝ) (h : NodeEquations V) : term888 realArithmetic V = V 888 := by
  rw [term888,term887_correct V h,term713_correct V h]
  exact (h 888 (.mul 887 713) gate888).symm
def term889 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term881 A v) (term888 A v)
private theorem gate889 : checkedNodeGate 889 (.add 881 888) = true := by decide +kernel
theorem term889_correct (V : ℕ → ℝ) (h : NodeEquations V) : term889 realArithmetic V = V 889 := by
  rw [term889,term881_correct V h,term888_correct V h]
  exact (h 889 (.add 881 888) gate889).symm
def term890 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term707 A v)
private theorem gate890 : checkedNodeGate 890 (.mul 403 707) = true := by decide +kernel
theorem term890_correct (V : ℕ → ℝ) (h : NodeEquations V) : term890 realArithmetic V = V 890 := by
  rw [term890,term403_correct V h,term707_correct V h]
  exact (h 890 (.mul 403 707) gate890).symm
def term891 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term890 A v) (term323 A v)
private theorem gate891 : checkedNodeGate 891 (.mul 890 323) = true := by decide +kernel
theorem term891_correct (V : ℕ → ℝ) (h : NodeEquations V) : term891 realArithmetic V = V 891 := by
  rw [term891,term890_correct V h,term323_correct V h]
  exact (h 891 (.mul 890 323) gate891).symm
def term892 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term327 A v)
private theorem gate892 : checkedNodeGate 892 (.mul 407 327) = true := by decide +kernel
theorem term892_correct (V : ℕ → ℝ) (h : NodeEquations V) : term892 realArithmetic V = V 892 := by
  rw [term892,term407_correct V h,term327_correct V h]
  exact (h 892 (.mul 407 327) gate892).symm
def term893 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term891 A v) (term892 A v)
private theorem gate893 : checkedNodeGate 893 (.add 891 892) = true := by decide +kernel
theorem term893_correct (V : ℕ → ℝ) (h : NodeEquations V) : term893 realArithmetic V = V 893 := by
  rw [term893,term891_correct V h,term892_correct V h]
  exact (h 893 (.add 891 892) gate893).symm
def term894 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term893 A v) (term126 A v)
private theorem gate894 : checkedNodeGate 894 (.mul 893 126) = true := by decide +kernel
theorem term894_correct (V : ℕ → ℝ) (h : NodeEquations V) : term894 realArithmetic V = V 894 := by
  rw [term894,term893_correct V h,term126_correct V h]
  exact (h 894 (.mul 893 126) gate894).symm
def term895 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term894 A v) (term773 A v)
private theorem gate895 : checkedNodeGate 895 (.mul 894 773) = true := by decide +kernel
theorem term895_correct (V : ℕ → ℝ) (h : NodeEquations V) : term895 realArithmetic V = V 895 := by
  rw [term895,term894_correct V h,term773_correct V h]
  exact (h 895 (.mul 894 773) gate895).symm
def term896 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term889 A v) (term895 A v)
private theorem gate896 : checkedNodeGate 896 (.add 889 895) = true := by decide +kernel
theorem term896_correct (V : ℕ → ℝ) (h : NodeEquations V) : term896 realArithmetic V = V 896 := by
  rw [term896,term889_correct V h,term895_correct V h]
  exact (h 896 (.add 889 895) gate896).symm
def term897 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1620
private theorem gate897 : checkedNodeGate 897 (.constant (1620:ℚ)) = true := by decide +kernel
theorem term897_correct (V : ℕ → ℝ) (h : NodeEquations V) : term897 realArithmetic V = V 897 := by
  rw [term897]
  have hh := h 897 (.constant (1620:ℚ)) gate897
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term898 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term897 A v)
private theorem gate898 : checkedNodeGate 898 (.mul 403 897) = true := by decide +kernel
theorem term898_correct (V : ℕ → ℝ) (h : NodeEquations V) : term898 realArithmetic V = V 898 := by
  rw [term898,term403_correct V h,term897_correct V h]
  exact (h 898 (.mul 403 897) gate898).symm
def term899 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term898 A v) (term339 A v)
private theorem gate899 : checkedNodeGate 899 (.mul 898 339) = true := by decide +kernel
theorem term899_correct (V : ℕ → ℝ) (h : NodeEquations V) : term899 realArithmetic V = V 899 := by
  rw [term899,term898_correct V h,term339_correct V h]
  exact (h 899 (.mul 898 339) gate899).symm
def term900 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term407 A v) (term343 A v)
private theorem gate900 : checkedNodeGate 900 (.mul 407 343) = true := by decide +kernel
theorem term900_correct (V : ℕ → ℝ) (h : NodeEquations V) : term900 realArithmetic V = V 900 := by
  rw [term900,term407_correct V h,term343_correct V h]
  exact (h 900 (.mul 407 343) gate900).symm
end Smale7.C07
