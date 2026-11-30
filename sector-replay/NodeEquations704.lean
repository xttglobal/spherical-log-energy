/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations640
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term773 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term772 A v)
private theorem gate773 : checkedNodeGate 773 (.inv 772) = true := by decide +kernel
theorem term773_correct (V : ℕ → ℝ) (h : NodeEquations V) : term773 realArithmetic V = V 773 := by
  rw [term773,term772_correct V h]
  exact (h 773 (.inv 772) gate773).symm
def term774 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term771 A v) (term773 A v)
private theorem gate774 : checkedNodeGate 774 (.mul 771 773) = true := by decide +kernel
theorem term774_correct (V : ℕ → ℝ) (h : NodeEquations V) : term774 realArithmetic V = V 774 := by
  rw [term774,term771_correct V h,term773_correct V h]
  exact (h 774 (.mul 771 773) gate774).symm
def term775 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term765 A v) (term774 A v)
private theorem gate775 : checkedNodeGate 775 (.add 765 774) = true := by decide +kernel
theorem term775_correct (V : ℕ → ℝ) (h : NodeEquations V) : term775 realArithmetic V = V 775 := by
  rw [term775,term765_correct V h,term774_correct V h]
  exact (h 775 (.add 765 774) gate775).symm
def term776 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1764
private theorem gate776 : checkedNodeGate 776 (.constant (1764:ℚ)) = true := by decide +kernel
theorem term776_correct (V : ℕ → ℝ) (h : NodeEquations V) : term776 realArithmetic V = V 776 := by
  rw [term776]
  have hh := h 776 (.constant (1764:ℚ)) gate776
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term777 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term776 A v)
private theorem gate777 : checkedNodeGate 777 (.mul 371 776) = true := by decide +kernel
theorem term777_correct (V : ℕ → ℝ) (h : NodeEquations V) : term777 realArithmetic V = V 777 := by
  rw [term777,term371_correct V h,term776_correct V h]
  exact (h 777 (.mul 371 776) gate777).symm
def term778 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term777 A v) (term371 A v)
private theorem gate778 : checkedNodeGate 778 (.mul 777 371) = true := by decide +kernel
theorem term778_correct (V : ℕ → ℝ) (h : NodeEquations V) : term778 realArithmetic V = V 778 := by
  rw [term778,term777_correct V h,term371_correct V h]
  exact (h 778 (.mul 777 371) gate778).symm
def term779 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term375 A v)
private theorem gate779 : checkedNodeGate 779 (.mul 375 375) = true := by decide +kernel
theorem term779_correct (V : ℕ → ℝ) (h : NodeEquations V) : term779 realArithmetic V = V 779 := by
  rw [term779,term375_correct V h]
  exact (h 779 (.mul 375 375) gate779).symm
def term780 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term778 A v) (term779 A v)
private theorem gate780 : checkedNodeGate 780 (.add 778 779) = true := by decide +kernel
theorem term780_correct (V : ℕ → ℝ) (h : NodeEquations V) : term780 realArithmetic V = V 780 := by
  rw [term780,term778_correct V h,term779_correct V h]
  exact (h 780 (.add 778 779) gate780).symm
def term781 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term780 A v) (term95 A v)
private theorem gate781 : checkedNodeGate 781 (.mul 780 95) = true := by decide +kernel
theorem term781_correct (V : ℕ → ℝ) (h : NodeEquations V) : term781 realArithmetic V = V 781 := by
  rw [term781,term780_correct V h,term95_correct V h]
  exact (h 781 (.mul 780 95) gate781).symm
def term782 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term716 A v)
private theorem gate782 : checkedNodeGate 782 (.inv 716) = true := by decide +kernel
theorem term782_correct (V : ℕ → ℝ) (h : NodeEquations V) : term782 realArithmetic V = V 782 := by
  rw [term782,term716_correct V h]
  exact (h 782 (.inv 716) gate782).symm
def term783 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term781 A v) (term782 A v)
private theorem gate783 : checkedNodeGate 783 (.mul 781 782) = true := by decide +kernel
theorem term783_correct (V : ℕ → ℝ) (h : NodeEquations V) : term783 realArithmetic V = V 783 := by
  rw [term783,term781_correct V h,term782_correct V h]
  exact (h 783 (.mul 781 782) gate783).symm
def term784 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term775 A v) (term783 A v)
private theorem gate784 : checkedNodeGate 784 (.add 775 783) = true := by decide +kernel
theorem term784_correct (V : ℕ → ℝ) (h : NodeEquations V) : term784 realArithmetic V = V 784 := by
  rw [term784,term775_correct V h,term783_correct V h]
  exact (h 784 (.add 775 783) gate784).symm
def term785 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 96
private theorem gate785 : checkedNodeGate 785 (.constant (96:ℚ)) = true := by decide +kernel
theorem term785_correct (V : ℕ → ℝ) (h : NodeEquations V) : term785 realArithmetic V = V 785 := by
  rw [term785]
  have hh := h 785 (.constant (96:ℚ)) gate785
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term786 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term785 A v)
private theorem gate786 : checkedNodeGate 786 (.mul 387 785) = true := by decide +kernel
theorem term786_correct (V : ℕ → ℝ) (h : NodeEquations V) : term786 realArithmetic V = V 786 := by
  rw [term786,term387_correct V h,term785_correct V h]
  exact (h 786 (.mul 387 785) gate786).symm
def term787 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term786 A v) (term467 A v)
private theorem gate787 : checkedNodeGate 787 (.mul 786 467) = true := by decide +kernel
theorem term787_correct (V : ℕ → ℝ) (h : NodeEquations V) : term787 realArithmetic V = V 787 := by
  rw [term787,term786_correct V h,term467_correct V h]
  exact (h 787 (.mul 786 467) gate787).symm
def term788 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term480 A v)
private theorem gate788 : checkedNodeGate 788 (.mul 391 480) = true := by decide +kernel
theorem term788_correct (V : ℕ → ℝ) (h : NodeEquations V) : term788 realArithmetic V = V 788 := by
  rw [term788,term391_correct V h,term480_correct V h]
  exact (h 788 (.mul 391 480) gate788).symm
def term789 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term787 A v) (term788 A v)
private theorem gate789 : checkedNodeGate 789 (.add 787 788) = true := by decide +kernel
theorem term789_correct (V : ℕ → ℝ) (h : NodeEquations V) : term789 realArithmetic V = V 789 := by
  rw [term789,term787_correct V h,term788_correct V h]
  exact (h 789 (.add 787 788) gate789).symm
def term790 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term789 A v) (term126 A v)
private theorem gate790 : checkedNodeGate 790 (.mul 789 126) = true := by decide +kernel
theorem term790_correct (V : ℕ → ℝ) (h : NodeEquations V) : term790 realArithmetic V = V 790 := by
  rw [term790,term789_correct V h,term126_correct V h]
  exact (h 790 (.mul 789 126) gate790).symm
def term791 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 50
private theorem gate791 : checkedNodeGate 791 (.constant (50:ℚ)) = true := by decide +kernel
theorem term791_correct (V : ℕ → ℝ) (h : NodeEquations V) : term791 realArithmetic V = V 791 := by
  rw [term791]
  have hh := h 791 (.constant (50:ℚ)) gate791
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term792 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term791 A v)
private theorem gate792 : checkedNodeGate 792 (.inv 791) = true := by decide +kernel
theorem term792_correct (V : ℕ → ℝ) (h : NodeEquations V) : term792 realArithmetic V = V 792 := by
  rw [term792,term791_correct V h]
  exact (h 792 (.inv 791) gate792).symm
def term793 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term790 A v) (term792 A v)
private theorem gate793 : checkedNodeGate 793 (.mul 790 792) = true := by decide +kernel
theorem term793_correct (V : ℕ → ℝ) (h : NodeEquations V) : term793 realArithmetic V = V 793 := by
  rw [term793,term790_correct V h,term792_correct V h]
  exact (h 793 (.mul 790 792) gate793).symm
def term794 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term784 A v) (term793 A v)
private theorem gate794 : checkedNodeGate 794 (.add 784 793) = true := by decide +kernel
theorem term794_correct (V : ℕ → ℝ) (h : NodeEquations V) : term794 realArithmetic V = V 794 := by
  rw [term794,term784_correct V h,term793_correct V h]
  exact (h 794 (.add 784 793) gate794).symm
def term795 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term582 A v)
private theorem gate795 : checkedNodeGate 795 (.mul 387 582) = true := by decide +kernel
theorem term795_correct (V : ℕ → ℝ) (h : NodeEquations V) : term795 realArithmetic V = V 795 := by
  rw [term795,term387_correct V h,term582_correct V h]
  exact (h 795 (.mul 387 582) gate795).symm
def term796 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term795 A v) (term275 A v)
private theorem gate796 : checkedNodeGate 796 (.mul 795 275) = true := by decide +kernel
theorem term796_correct (V : ℕ → ℝ) (h : NodeEquations V) : term796 realArithmetic V = V 796 := by
  rw [term796,term795_correct V h,term275_correct V h]
  exact (h 796 (.mul 795 275) gate796).symm
def term797 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term279 A v)
private theorem gate797 : checkedNodeGate 797 (.mul 391 279) = true := by decide +kernel
theorem term797_correct (V : ℕ → ℝ) (h : NodeEquations V) : term797 realArithmetic V = V 797 := by
  rw [term797,term391_correct V h,term279_correct V h]
  exact (h 797 (.mul 391 279) gate797).symm
def term798 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term796 A v) (term797 A v)
private theorem gate798 : checkedNodeGate 798 (.add 796 797) = true := by decide +kernel
theorem term798_correct (V : ℕ → ℝ) (h : NodeEquations V) : term798 realArithmetic V = V 798 := by
  rw [term798,term796_correct V h,term797_correct V h]
  exact (h 798 (.add 796 797) gate798).symm
def term799 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term798 A v) (term126 A v)
private theorem gate799 : checkedNodeGate 799 (.mul 798 126) = true := by decide +kernel
theorem term799_correct (V : ℕ → ℝ) (h : NodeEquations V) : term799 realArithmetic V = V 799 := by
  rw [term799,term798_correct V h,term126_correct V h]
  exact (h 799 (.mul 798 126) gate799).symm
def term800 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term799 A v) (term647 A v)
private theorem gate800 : checkedNodeGate 800 (.mul 799 647) = true := by decide +kernel
theorem term800_correct (V : ℕ → ℝ) (h : NodeEquations V) : term800 realArithmetic V = V 800 := by
  rw [term800,term799_correct V h,term647_correct V h]
  exact (h 800 (.mul 799 647) gate800).symm
def term801 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term794 A v) (term800 A v)
private theorem gate801 : checkedNodeGate 801 (.add 794 800) = true := by decide +kernel
theorem term801_correct (V : ℕ → ℝ) (h : NodeEquations V) : term801 realArithmetic V = V 801 := by
  rw [term801,term794_correct V h,term800_correct V h]
  exact (h 801 (.add 794 800) gate801).symm
def term802 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term599 A v)
private theorem gate802 : checkedNodeGate 802 (.mul 387 599) = true := by decide +kernel
theorem term802_correct (V : ℕ → ℝ) (h : NodeEquations V) : term802 realArithmetic V = V 802 := by
  rw [term802,term387_correct V h,term599_correct V h]
  exact (h 802 (.mul 387 599) gate802).symm
def term803 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term802 A v) (term292 A v)
private theorem gate803 : checkedNodeGate 803 (.mul 802 292) = true := by decide +kernel
theorem term803_correct (V : ℕ → ℝ) (h : NodeEquations V) : term803 realArithmetic V = V 803 := by
  rw [term803,term802_correct V h,term292_correct V h]
  exact (h 803 (.mul 802 292) gate803).symm
def term804 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term295 A v)
private theorem gate804 : checkedNodeGate 804 (.mul 391 295) = true := by decide +kernel
theorem term804_correct (V : ℕ → ℝ) (h : NodeEquations V) : term804 realArithmetic V = V 804 := by
  rw [term804,term391_correct V h,term295_correct V h]
  exact (h 804 (.mul 391 295) gate804).symm
def term805 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term803 A v) (term804 A v)
private theorem gate805 : checkedNodeGate 805 (.add 803 804) = true := by decide +kernel
theorem term805_correct (V : ℕ → ℝ) (h : NodeEquations V) : term805 realArithmetic V = V 805 := by
  rw [term805,term803_correct V h,term804_correct V h]
  exact (h 805 (.add 803 804) gate805).symm
def term806 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term805 A v) (term126 A v)
private theorem gate806 : checkedNodeGate 806 (.mul 805 126) = true := by decide +kernel
theorem term806_correct (V : ℕ → ℝ) (h : NodeEquations V) : term806 realArithmetic V = V 806 := by
  rw [term806,term805_correct V h,term126_correct V h]
  exact (h 806 (.mul 805 126) gate806).symm
def term807 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term806 A v) (term656 A v)
private theorem gate807 : checkedNodeGate 807 (.mul 806 656) = true := by decide +kernel
theorem term807_correct (V : ℕ → ℝ) (h : NodeEquations V) : term807 realArithmetic V = V 807 := by
  rw [term807,term806_correct V h,term656_correct V h]
  exact (h 807 (.mul 806 656) gate807).symm
def term808 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term801 A v) (term807 A v)
private theorem gate808 : checkedNodeGate 808 (.add 801 807) = true := by decide +kernel
theorem term808_correct (V : ℕ → ℝ) (h : NodeEquations V) : term808 realArithmetic V = V 808 := by
  rw [term808,term801_correct V h,term807_correct V h]
  exact (h 808 (.add 801 807) gate808).symm
def term809 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term690 A v)
private theorem gate809 : checkedNodeGate 809 (.mul 387 690) = true := by decide +kernel
theorem term809_correct (V : ℕ → ℝ) (h : NodeEquations V) : term809 realArithmetic V = V 809 := by
  rw [term809,term387_correct V h,term690_correct V h]
  exact (h 809 (.mul 387 690) gate809).symm
def term810 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term809 A v) (term307 A v)
private theorem gate810 : checkedNodeGate 810 (.mul 809 307) = true := by decide +kernel
theorem term810_correct (V : ℕ → ℝ) (h : NodeEquations V) : term810 realArithmetic V = V 810 := by
  rw [term810,term809_correct V h,term307_correct V h]
  exact (h 810 (.mul 809 307) gate810).symm
def term811 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term311 A v)
private theorem gate811 : checkedNodeGate 811 (.mul 391 311) = true := by decide +kernel
theorem term811_correct (V : ℕ → ℝ) (h : NodeEquations V) : term811 realArithmetic V = V 811 := by
  rw [term811,term391_correct V h,term311_correct V h]
  exact (h 811 (.mul 391 311) gate811).symm
def term812 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term810 A v) (term811 A v)
private theorem gate812 : checkedNodeGate 812 (.add 810 811) = true := by decide +kernel
theorem term812_correct (V : ℕ → ℝ) (h : NodeEquations V) : term812 realArithmetic V = V 812 := by
  rw [term812,term810_correct V h,term811_correct V h]
  exact (h 812 (.add 810 811) gate812).symm
def term813 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term812 A v) (term126 A v)
private theorem gate813 : checkedNodeGate 813 (.mul 812 126) = true := by decide +kernel
theorem term813_correct (V : ℕ → ℝ) (h : NodeEquations V) : term813 realArithmetic V = V 813 := by
  rw [term813,term812_correct V h,term126_correct V h]
  exact (h 813 (.mul 812 126) gate813).symm
def term814 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term813 A v) (term704 A v)
private theorem gate814 : checkedNodeGate 814 (.mul 813 704) = true := by decide +kernel
theorem term814_correct (V : ℕ → ℝ) (h : NodeEquations V) : term814 realArithmetic V = V 814 := by
  rw [term814,term813_correct V h,term704_correct V h]
  exact (h 814 (.mul 813 704) gate814).symm
def term815 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term808 A v) (term814 A v)
private theorem gate815 : checkedNodeGate 815 (.add 808 814) = true := by decide +kernel
theorem term815_correct (V : ℕ → ℝ) (h : NodeEquations V) : term815 realArithmetic V = V 815 := by
  rw [term815,term808_correct V h,term814_correct V h]
  exact (h 815 (.add 808 814) gate815).symm
def term816 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1152
private theorem gate816 : checkedNodeGate 816 (.constant (1152:ℚ)) = true := by decide +kernel
theorem term816_correct (V : ℕ → ℝ) (h : NodeEquations V) : term816 realArithmetic V = V 816 := by
  rw [term816]
  have hh := h 816 (.constant (1152:ℚ)) gate816
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term817 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term816 A v)
private theorem gate817 : checkedNodeGate 817 (.mul 387 816) = true := by decide +kernel
theorem term817_correct (V : ℕ → ℝ) (h : NodeEquations V) : term817 realArithmetic V = V 817 := by
  rw [term817,term387_correct V h,term816_correct V h]
  exact (h 817 (.mul 387 816) gate817).symm
def term818 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term817 A v) (term323 A v)
private theorem gate818 : checkedNodeGate 818 (.mul 817 323) = true := by decide +kernel
theorem term818_correct (V : ℕ → ℝ) (h : NodeEquations V) : term818 realArithmetic V = V 818 := by
  rw [term818,term817_correct V h,term323_correct V h]
  exact (h 818 (.mul 817 323) gate818).symm
def term819 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term327 A v)
private theorem gate819 : checkedNodeGate 819 (.mul 391 327) = true := by decide +kernel
theorem term819_correct (V : ℕ → ℝ) (h : NodeEquations V) : term819 realArithmetic V = V 819 := by
  rw [term819,term391_correct V h,term327_correct V h]
  exact (h 819 (.mul 391 327) gate819).symm
def term820 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term818 A v) (term819 A v)
private theorem gate820 : checkedNodeGate 820 (.add 818 819) = true := by decide +kernel
theorem term820_correct (V : ℕ → ℝ) (h : NodeEquations V) : term820 realArithmetic V = V 820 := by
  rw [term820,term818_correct V h,term819_correct V h]
  exact (h 820 (.add 818 819) gate820).symm
def term821 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term820 A v) (term126 A v)
private theorem gate821 : checkedNodeGate 821 (.mul 820 126) = true := by decide +kernel
theorem term821_correct (V : ℕ → ℝ) (h : NodeEquations V) : term821 realArithmetic V = V 821 := by
  rw [term821,term820_correct V h,term126_correct V h]
  exact (h 821 (.mul 820 126) gate821).symm
def term822 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term821 A v) (term713 A v)
private theorem gate822 : checkedNodeGate 822 (.mul 821 713) = true := by decide +kernel
theorem term822_correct (V : ℕ → ℝ) (h : NodeEquations V) : term822 realArithmetic V = V 822 := by
  rw [term822,term821_correct V h,term713_correct V h]
  exact (h 822 (.mul 821 713) gate822).symm
def term823 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term815 A v) (term822 A v)
private theorem gate823 : checkedNodeGate 823 (.add 815 822) = true := by decide +kernel
theorem term823_correct (V : ℕ → ℝ) (h : NodeEquations V) : term823 realArithmetic V = V 823 := by
  rw [term823,term815_correct V h,term822_correct V h]
  exact (h 823 (.add 815 822) gate823).symm
def term824 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1440
private theorem gate824 : checkedNodeGate 824 (.constant (1440:ℚ)) = true := by decide +kernel
theorem term824_correct (V : ℕ → ℝ) (h : NodeEquations V) : term824 realArithmetic V = V 824 := by
  rw [term824]
  have hh := h 824 (.constant (1440:ℚ)) gate824
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term825 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term824 A v)
private theorem gate825 : checkedNodeGate 825 (.mul 387 824) = true := by decide +kernel
theorem term825_correct (V : ℕ → ℝ) (h : NodeEquations V) : term825 realArithmetic V = V 825 := by
  rw [term825,term387_correct V h,term824_correct V h]
  exact (h 825 (.mul 387 824) gate825).symm
def term826 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term825 A v) (term339 A v)
private theorem gate826 : checkedNodeGate 826 (.mul 825 339) = true := by decide +kernel
theorem term826_correct (V : ℕ → ℝ) (h : NodeEquations V) : term826 realArithmetic V = V 826 := by
  rw [term826,term825_correct V h,term339_correct V h]
  exact (h 826 (.mul 825 339) gate826).symm
def term827 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term343 A v)
private theorem gate827 : checkedNodeGate 827 (.mul 391 343) = true := by decide +kernel
theorem term827_correct (V : ℕ → ℝ) (h : NodeEquations V) : term827 realArithmetic V = V 827 := by
  rw [term827,term391_correct V h,term343_correct V h]
  exact (h 827 (.mul 391 343) gate827).symm
def term828 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term826 A v) (term827 A v)
private theorem gate828 : checkedNodeGate 828 (.add 826 827) = true := by decide +kernel
theorem term828_correct (V : ℕ → ℝ) (h : NodeEquations V) : term828 realArithmetic V = V 828 := by
  rw [term828,term826_correct V h,term827_correct V h]
  exact (h 828 (.add 826 827) gate828).symm
def term829 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term828 A v) (term126 A v)
private theorem gate829 : checkedNodeGate 829 (.mul 828 126) = true := by decide +kernel
theorem term829_correct (V : ℕ → ℝ) (h : NodeEquations V) : term829 realArithmetic V = V 829 := by
  rw [term829,term828_correct V h,term126_correct V h]
  exact (h 829 (.mul 828 126) gate829).symm
def term830 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term829 A v) (term773 A v)
private theorem gate830 : checkedNodeGate 830 (.mul 829 773) = true := by decide +kernel
theorem term830_correct (V : ℕ → ℝ) (h : NodeEquations V) : term830 realArithmetic V = V 830 := by
  rw [term830,term829_correct V h,term773_correct V h]
  exact (h 830 (.mul 829 773) gate830).symm
def term831 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term823 A v) (term830 A v)
private theorem gate831 : checkedNodeGate 831 (.add 823 830) = true := by decide +kernel
theorem term831_correct (V : ℕ → ℝ) (h : NodeEquations V) : term831 realArithmetic V = V 831 := by
  rw [term831,term823_correct V h,term830_correct V h]
  exact (h 831 (.add 823 830) gate831).symm
def term832 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1728
private theorem gate832 : checkedNodeGate 832 (.constant (1728:ℚ)) = true := by decide +kernel
theorem term832_correct (V : ℕ → ℝ) (h : NodeEquations V) : term832 realArithmetic V = V 832 := by
  rw [term832]
  have hh := h 832 (.constant (1728:ℚ)) gate832
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term833 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term832 A v)
private theorem gate833 : checkedNodeGate 833 (.mul 387 832) = true := by decide +kernel
theorem term833_correct (V : ℕ → ℝ) (h : NodeEquations V) : term833 realArithmetic V = V 833 := by
  rw [term833,term387_correct V h,term832_correct V h]
  exact (h 833 (.mul 387 832) gate833).symm
def term834 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term833 A v) (term355 A v)
private theorem gate834 : checkedNodeGate 834 (.mul 833 355) = true := by decide +kernel
theorem term834_correct (V : ℕ → ℝ) (h : NodeEquations V) : term834 realArithmetic V = V 834 := by
  rw [term834,term833_correct V h,term355_correct V h]
  exact (h 834 (.mul 833 355) gate834).symm
def term835 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term391 A v) (term359 A v)
private theorem gate835 : checkedNodeGate 835 (.mul 391 359) = true := by decide +kernel
theorem term835_correct (V : ℕ → ℝ) (h : NodeEquations V) : term835 realArithmetic V = V 835 := by
  rw [term835,term391_correct V h,term359_correct V h]
  exact (h 835 (.mul 391 359) gate835).symm
def term836 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term834 A v) (term835 A v)
private theorem gate836 : checkedNodeGate 836 (.add 834 835) = true := by decide +kernel
theorem term836_correct (V : ℕ → ℝ) (h : NodeEquations V) : term836 realArithmetic V = V 836 := by
  rw [term836,term834_correct V h,term835_correct V h]
  exact (h 836 (.add 834 835) gate836).symm
end Smale7.C07
