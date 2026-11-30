/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations576
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term709 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term708 A v) (term355 A v)
private theorem gate709 : checkedNodeGate 709 (.mul 708 355) = true := by decide +kernel
theorem term709_correct (V : ℕ → ℝ) (h : NodeEquations V) : term709 realArithmetic V = V 709 := by
  rw [term709,term708_correct V h,term355_correct V h]
  exact (h 709 (.mul 708 355) gate709).symm
def term710 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term359 A v) (term359 A v)
private theorem gate710 : checkedNodeGate 710 (.mul 359 359) = true := by decide +kernel
theorem term710_correct (V : ℕ → ℝ) (h : NodeEquations V) : term710 realArithmetic V = V 710 := by
  rw [term710,term359_correct V h]
  exact (h 710 (.mul 359 359) gate710).symm
def term711 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term709 A v) (term710 A v)
private theorem gate711 : checkedNodeGate 711 (.add 709 710) = true := by decide +kernel
theorem term711_correct (V : ℕ → ℝ) (h : NodeEquations V) : term711 realArithmetic V = V 711 := by
  rw [term711,term709_correct V h,term710_correct V h]
  exact (h 711 (.add 709 710) gate711).symm
def term712 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term711 A v) (term95 A v)
private theorem gate712 : checkedNodeGate 712 (.mul 711 95) = true := by decide +kernel
theorem term712_correct (V : ℕ → ℝ) (h : NodeEquations V) : term712 realArithmetic V = V 712 := by
  rw [term712,term711_correct V h,term95_correct V h]
  exact (h 712 (.mul 711 95) gate712).symm
def term713 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term452 A v)
private theorem gate713 : checkedNodeGate 713 (.inv 452) = true := by decide +kernel
theorem term713_correct (V : ℕ → ℝ) (h : NodeEquations V) : term713 realArithmetic V = V 713 := by
  rw [term713,term452_correct V h]
  exact (h 713 (.inv 452) gate713).symm
def term714 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term712 A v) (term713 A v)
private theorem gate714 : checkedNodeGate 714 (.mul 712 713) = true := by decide +kernel
theorem term714_correct (V : ℕ → ℝ) (h : NodeEquations V) : term714 realArithmetic V = V 714 := by
  rw [term714,term712_correct V h,term713_correct V h]
  exact (h 714 (.mul 712 713) gate714).symm
def term715 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term706 A v) (term714 A v)
private theorem gate715 : checkedNodeGate 715 (.add 706 714) = true := by decide +kernel
theorem term715_correct (V : ℕ → ℝ) (h : NodeEquations V) : term715 realArithmetic V = V 715 := by
  rw [term715,term706_correct V h,term714_correct V h]
  exact (h 715 (.add 706 714) gate715).symm
def term716 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 84
private theorem gate716 : checkedNodeGate 716 (.constant (84:ℚ)) = true := by decide +kernel
theorem term716_correct (V : ℕ → ℝ) (h : NodeEquations V) : term716 realArithmetic V = V 716 := by
  rw [term716]
  have hh := h 716 (.constant (84:ℚ)) gate716
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term717 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term716 A v)
private theorem gate717 : checkedNodeGate 717 (.mul 371 716) = true := by decide +kernel
theorem term717_correct (V : ℕ → ℝ) (h : NodeEquations V) : term717 realArithmetic V = V 717 := by
  rw [term717,term371_correct V h,term716_correct V h]
  exact (h 717 (.mul 371 716) gate717).symm
def term718 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term717 A v) (term467 A v)
private theorem gate718 : checkedNodeGate 718 (.mul 717 467) = true := by decide +kernel
theorem term718_correct (V : ℕ → ℝ) (h : NodeEquations V) : term718 realArithmetic V = V 718 := by
  rw [term718,term717_correct V h,term467_correct V h]
  exact (h 718 (.mul 717 467) gate718).symm
def term719 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term480 A v)
private theorem gate719 : checkedNodeGate 719 (.mul 375 480) = true := by decide +kernel
theorem term719_correct (V : ℕ → ℝ) (h : NodeEquations V) : term719 realArithmetic V = V 719 := by
  rw [term719,term375_correct V h,term480_correct V h]
  exact (h 719 (.mul 375 480) gate719).symm
def term720 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term718 A v) (term719 A v)
private theorem gate720 : checkedNodeGate 720 (.add 718 719) = true := by decide +kernel
theorem term720_correct (V : ℕ → ℝ) (h : NodeEquations V) : term720 realArithmetic V = V 720 := by
  rw [term720,term718_correct V h,term719_correct V h]
  exact (h 720 (.add 718 719) gate720).symm
def term721 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term720 A v) (term126 A v)
private theorem gate721 : checkedNodeGate 721 (.mul 720 126) = true := by decide +kernel
theorem term721_correct (V : ℕ → ℝ) (h : NodeEquations V) : term721 realArithmetic V = V 721 := by
  rw [term721,term720_correct V h,term126_correct V h]
  exact (h 721 (.mul 720 126) gate721).symm
def term722 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 44
private theorem gate722 : checkedNodeGate 722 (.constant (44:ℚ)) = true := by decide +kernel
theorem term722_correct (V : ℕ → ℝ) (h : NodeEquations V) : term722 realArithmetic V = V 722 := by
  rw [term722]
  have hh := h 722 (.constant (44:ℚ)) gate722
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term723 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term722 A v)
private theorem gate723 : checkedNodeGate 723 (.inv 722) = true := by decide +kernel
theorem term723_correct (V : ℕ → ℝ) (h : NodeEquations V) : term723 realArithmetic V = V 723 := by
  rw [term723,term722_correct V h]
  exact (h 723 (.inv 722) gate723).symm
def term724 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term721 A v) (term723 A v)
private theorem gate724 : checkedNodeGate 724 (.mul 721 723) = true := by decide +kernel
theorem term724_correct (V : ℕ → ℝ) (h : NodeEquations V) : term724 realArithmetic V = V 724 := by
  rw [term724,term721_correct V h,term723_correct V h]
  exact (h 724 (.mul 721 723) gate724).symm
def term725 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term715 A v) (term724 A v)
private theorem gate725 : checkedNodeGate 725 (.add 715 724) = true := by decide +kernel
theorem term725_correct (V : ℕ → ℝ) (h : NodeEquations V) : term725 realArithmetic V = V 725 := by
  rw [term725,term715_correct V h,term724_correct V h]
  exact (h 725 (.add 715 724) gate725).symm
def term726 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 252
private theorem gate726 : checkedNodeGate 726 (.constant (252:ℚ)) = true := by decide +kernel
theorem term726_correct (V : ℕ → ℝ) (h : NodeEquations V) : term726 realArithmetic V = V 726 := by
  rw [term726]
  have hh := h 726 (.constant (252:ℚ)) gate726
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term727 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term726 A v)
private theorem gate727 : checkedNodeGate 727 (.mul 371 726) = true := by decide +kernel
theorem term727_correct (V : ℕ → ℝ) (h : NodeEquations V) : term727 realArithmetic V = V 727 := by
  rw [term727,term371_correct V h,term726_correct V h]
  exact (h 727 (.mul 371 726) gate727).symm
def term728 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term727 A v) (term275 A v)
private theorem gate728 : checkedNodeGate 728 (.mul 727 275) = true := by decide +kernel
theorem term728_correct (V : ℕ → ℝ) (h : NodeEquations V) : term728 realArithmetic V = V 728 := by
  rw [term728,term727_correct V h,term275_correct V h]
  exact (h 728 (.mul 727 275) gate728).symm
def term729 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term279 A v)
private theorem gate729 : checkedNodeGate 729 (.mul 375 279) = true := by decide +kernel
theorem term729_correct (V : ℕ → ℝ) (h : NodeEquations V) : term729 realArithmetic V = V 729 := by
  rw [term729,term375_correct V h,term279_correct V h]
  exact (h 729 (.mul 375 279) gate729).symm
def term730 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term728 A v) (term729 A v)
private theorem gate730 : checkedNodeGate 730 (.add 728 729) = true := by decide +kernel
theorem term730_correct (V : ℕ → ℝ) (h : NodeEquations V) : term730 realArithmetic V = V 730 := by
  rw [term730,term728_correct V h,term729_correct V h]
  exact (h 730 (.add 728 729) gate730).symm
def term731 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term730 A v) (term126 A v)
private theorem gate731 : checkedNodeGate 731 (.mul 730 126) = true := by decide +kernel
theorem term731_correct (V : ℕ → ℝ) (h : NodeEquations V) : term731 realArithmetic V = V 731 := by
  rw [term731,term730_correct V h,term126_correct V h]
  exact (h 731 (.mul 730 126) gate731).symm
def term732 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term731 A v) (term605 A v)
private theorem gate732 : checkedNodeGate 732 (.mul 731 605) = true := by decide +kernel
theorem term732_correct (V : ℕ → ℝ) (h : NodeEquations V) : term732 realArithmetic V = V 732 := by
  rw [term732,term731_correct V h,term605_correct V h]
  exact (h 732 (.mul 731 605) gate732).symm
def term733 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term725 A v) (term732 A v)
private theorem gate733 : checkedNodeGate 733 (.add 725 732) = true := by decide +kernel
theorem term733_correct (V : ℕ → ℝ) (h : NodeEquations V) : term733 realArithmetic V = V 733 := by
  rw [term733,term725_correct V h,term732_correct V h]
  exact (h 733 (.add 725 732) gate733).symm
def term734 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 504
private theorem gate734 : checkedNodeGate 734 (.constant (504:ℚ)) = true := by decide +kernel
theorem term734_correct (V : ℕ → ℝ) (h : NodeEquations V) : term734 realArithmetic V = V 734 := by
  rw [term734]
  have hh := h 734 (.constant (504:ℚ)) gate734
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term735 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term734 A v)
private theorem gate735 : checkedNodeGate 735 (.mul 371 734) = true := by decide +kernel
theorem term735_correct (V : ℕ → ℝ) (h : NodeEquations V) : term735 realArithmetic V = V 735 := by
  rw [term735,term371_correct V h,term734_correct V h]
  exact (h 735 (.mul 371 734) gate735).symm
def term736 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term735 A v) (term292 A v)
private theorem gate736 : checkedNodeGate 736 (.mul 735 292) = true := by decide +kernel
theorem term736_correct (V : ℕ → ℝ) (h : NodeEquations V) : term736 realArithmetic V = V 736 := by
  rw [term736,term735_correct V h,term292_correct V h]
  exact (h 736 (.mul 735 292) gate736).symm
def term737 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term295 A v)
private theorem gate737 : checkedNodeGate 737 (.mul 375 295) = true := by decide +kernel
theorem term737_correct (V : ℕ → ℝ) (h : NodeEquations V) : term737 realArithmetic V = V 737 := by
  rw [term737,term375_correct V h,term295_correct V h]
  exact (h 737 (.mul 375 295) gate737).symm
def term738 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term736 A v) (term737 A v)
private theorem gate738 : checkedNodeGate 738 (.add 736 737) = true := by decide +kernel
theorem term738_correct (V : ℕ → ℝ) (h : NodeEquations V) : term738 realArithmetic V = V 738 := by
  rw [term738,term736_correct V h,term737_correct V h]
  exact (h 738 (.add 736 737) gate738).symm
def term739 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term738 A v) (term126 A v)
private theorem gate739 : checkedNodeGate 739 (.mul 738 126) = true := by decide +kernel
theorem term739_correct (V : ℕ → ℝ) (h : NodeEquations V) : term739 realArithmetic V = V 739 := by
  rw [term739,term738_correct V h,term126_correct V h]
  exact (h 739 (.mul 738 126) gate739).symm
def term740 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term739 A v) (term647 A v)
private theorem gate740 : checkedNodeGate 740 (.mul 739 647) = true := by decide +kernel
theorem term740_correct (V : ℕ → ℝ) (h : NodeEquations V) : term740 realArithmetic V = V 740 := by
  rw [term740,term739_correct V h,term647_correct V h]
  exact (h 740 (.mul 739 647) gate740).symm
def term741 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term733 A v) (term740 A v)
private theorem gate741 : checkedNodeGate 741 (.add 733 740) = true := by decide +kernel
theorem term741_correct (V : ℕ → ℝ) (h : NodeEquations V) : term741 realArithmetic V = V 741 := by
  rw [term741,term733_correct V h,term740_correct V h]
  exact (h 741 (.add 733 740) gate741).symm
def term742 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 756
private theorem gate742 : checkedNodeGate 742 (.constant (756:ℚ)) = true := by decide +kernel
theorem term742_correct (V : ℕ → ℝ) (h : NodeEquations V) : term742 realArithmetic V = V 742 := by
  rw [term742]
  have hh := h 742 (.constant (756:ℚ)) gate742
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term743 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term742 A v)
private theorem gate743 : checkedNodeGate 743 (.mul 371 742) = true := by decide +kernel
theorem term743_correct (V : ℕ → ℝ) (h : NodeEquations V) : term743 realArithmetic V = V 743 := by
  rw [term743,term371_correct V h,term742_correct V h]
  exact (h 743 (.mul 371 742) gate743).symm
def term744 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term743 A v) (term307 A v)
private theorem gate744 : checkedNodeGate 744 (.mul 743 307) = true := by decide +kernel
theorem term744_correct (V : ℕ → ℝ) (h : NodeEquations V) : term744 realArithmetic V = V 744 := by
  rw [term744,term743_correct V h,term307_correct V h]
  exact (h 744 (.mul 743 307) gate744).symm
def term745 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term311 A v)
private theorem gate745 : checkedNodeGate 745 (.mul 375 311) = true := by decide +kernel
theorem term745_correct (V : ℕ → ℝ) (h : NodeEquations V) : term745 realArithmetic V = V 745 := by
  rw [term745,term375_correct V h,term311_correct V h]
  exact (h 745 (.mul 375 311) gate745).symm
def term746 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term744 A v) (term745 A v)
private theorem gate746 : checkedNodeGate 746 (.add 744 745) = true := by decide +kernel
theorem term746_correct (V : ℕ → ℝ) (h : NodeEquations V) : term746 realArithmetic V = V 746 := by
  rw [term746,term744_correct V h,term745_correct V h]
  exact (h 746 (.add 744 745) gate746).symm
def term747 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term746 A v) (term126 A v)
private theorem gate747 : checkedNodeGate 747 (.mul 746 126) = true := by decide +kernel
theorem term747_correct (V : ℕ → ℝ) (h : NodeEquations V) : term747 realArithmetic V = V 747 := by
  rw [term747,term746_correct V h,term126_correct V h]
  exact (h 747 (.mul 746 126) gate747).symm
def term748 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term747 A v) (term656 A v)
private theorem gate748 : checkedNodeGate 748 (.mul 747 656) = true := by decide +kernel
theorem term748_correct (V : ℕ → ℝ) (h : NodeEquations V) : term748 realArithmetic V = V 748 := by
  rw [term748,term747_correct V h,term656_correct V h]
  exact (h 748 (.mul 747 656) gate748).symm
def term749 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term741 A v) (term748 A v)
private theorem gate749 : checkedNodeGate 749 (.add 741 748) = true := by decide +kernel
theorem term749_correct (V : ℕ → ℝ) (h : NodeEquations V) : term749 realArithmetic V = V 749 := by
  rw [term749,term741_correct V h,term748_correct V h]
  exact (h 749 (.add 741 748) gate749).symm
def term750 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1008
private theorem gate750 : checkedNodeGate 750 (.constant (1008:ℚ)) = true := by decide +kernel
theorem term750_correct (V : ℕ → ℝ) (h : NodeEquations V) : term750 realArithmetic V = V 750 := by
  rw [term750]
  have hh := h 750 (.constant (1008:ℚ)) gate750
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term751 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term750 A v)
private theorem gate751 : checkedNodeGate 751 (.mul 371 750) = true := by decide +kernel
theorem term751_correct (V : ℕ → ℝ) (h : NodeEquations V) : term751 realArithmetic V = V 751 := by
  rw [term751,term371_correct V h,term750_correct V h]
  exact (h 751 (.mul 371 750) gate751).symm
def term752 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term751 A v) (term323 A v)
private theorem gate752 : checkedNodeGate 752 (.mul 751 323) = true := by decide +kernel
theorem term752_correct (V : ℕ → ℝ) (h : NodeEquations V) : term752 realArithmetic V = V 752 := by
  rw [term752,term751_correct V h,term323_correct V h]
  exact (h 752 (.mul 751 323) gate752).symm
def term753 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term327 A v)
private theorem gate753 : checkedNodeGate 753 (.mul 375 327) = true := by decide +kernel
theorem term753_correct (V : ℕ → ℝ) (h : NodeEquations V) : term753 realArithmetic V = V 753 := by
  rw [term753,term375_correct V h,term327_correct V h]
  exact (h 753 (.mul 375 327) gate753).symm
def term754 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term752 A v) (term753 A v)
private theorem gate754 : checkedNodeGate 754 (.add 752 753) = true := by decide +kernel
theorem term754_correct (V : ℕ → ℝ) (h : NodeEquations V) : term754 realArithmetic V = V 754 := by
  rw [term754,term752_correct V h,term753_correct V h]
  exact (h 754 (.add 752 753) gate754).symm
def term755 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term754 A v) (term126 A v)
private theorem gate755 : checkedNodeGate 755 (.mul 754 126) = true := by decide +kernel
theorem term755_correct (V : ℕ → ℝ) (h : NodeEquations V) : term755 realArithmetic V = V 755 := by
  rw [term755,term754_correct V h,term126_correct V h]
  exact (h 755 (.mul 754 126) gate755).symm
def term756 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term755 A v) (term704 A v)
private theorem gate756 : checkedNodeGate 756 (.mul 755 704) = true := by decide +kernel
theorem term756_correct (V : ℕ → ℝ) (h : NodeEquations V) : term756 realArithmetic V = V 756 := by
  rw [term756,term755_correct V h,term704_correct V h]
  exact (h 756 (.mul 755 704) gate756).symm
def term757 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term749 A v) (term756 A v)
private theorem gate757 : checkedNodeGate 757 (.add 749 756) = true := by decide +kernel
theorem term757_correct (V : ℕ → ℝ) (h : NodeEquations V) : term757 realArithmetic V = V 757 := by
  rw [term757,term749_correct V h,term756_correct V h]
  exact (h 757 (.add 749 756) gate757).symm
def term758 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1260
private theorem gate758 : checkedNodeGate 758 (.constant (1260:ℚ)) = true := by decide +kernel
theorem term758_correct (V : ℕ → ℝ) (h : NodeEquations V) : term758 realArithmetic V = V 758 := by
  rw [term758]
  have hh := h 758 (.constant (1260:ℚ)) gate758
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term759 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term758 A v)
private theorem gate759 : checkedNodeGate 759 (.mul 371 758) = true := by decide +kernel
theorem term759_correct (V : ℕ → ℝ) (h : NodeEquations V) : term759 realArithmetic V = V 759 := by
  rw [term759,term371_correct V h,term758_correct V h]
  exact (h 759 (.mul 371 758) gate759).symm
def term760 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term759 A v) (term339 A v)
private theorem gate760 : checkedNodeGate 760 (.mul 759 339) = true := by decide +kernel
theorem term760_correct (V : ℕ → ℝ) (h : NodeEquations V) : term760 realArithmetic V = V 760 := by
  rw [term760,term759_correct V h,term339_correct V h]
  exact (h 760 (.mul 759 339) gate760).symm
def term761 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term343 A v)
private theorem gate761 : checkedNodeGate 761 (.mul 375 343) = true := by decide +kernel
theorem term761_correct (V : ℕ → ℝ) (h : NodeEquations V) : term761 realArithmetic V = V 761 := by
  rw [term761,term375_correct V h,term343_correct V h]
  exact (h 761 (.mul 375 343) gate761).symm
def term762 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term760 A v) (term761 A v)
private theorem gate762 : checkedNodeGate 762 (.add 760 761) = true := by decide +kernel
theorem term762_correct (V : ℕ → ℝ) (h : NodeEquations V) : term762 realArithmetic V = V 762 := by
  rw [term762,term760_correct V h,term761_correct V h]
  exact (h 762 (.add 760 761) gate762).symm
def term763 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term762 A v) (term126 A v)
private theorem gate763 : checkedNodeGate 763 (.mul 762 126) = true := by decide +kernel
theorem term763_correct (V : ℕ → ℝ) (h : NodeEquations V) : term763 realArithmetic V = V 763 := by
  rw [term763,term762_correct V h,term126_correct V h]
  exact (h 763 (.mul 762 126) gate763).symm
def term764 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term763 A v) (term713 A v)
private theorem gate764 : checkedNodeGate 764 (.mul 763 713) = true := by decide +kernel
theorem term764_correct (V : ℕ → ℝ) (h : NodeEquations V) : term764 realArithmetic V = V 764 := by
  rw [term764,term763_correct V h,term713_correct V h]
  exact (h 764 (.mul 763 713) gate764).symm
def term765 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term757 A v) (term764 A v)
private theorem gate765 : checkedNodeGate 765 (.add 757 764) = true := by decide +kernel
theorem term765_correct (V : ℕ → ℝ) (h : NodeEquations V) : term765 realArithmetic V = V 765 := by
  rw [term765,term757_correct V h,term764_correct V h]
  exact (h 765 (.add 757 764) gate765).symm
def term766 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1512
private theorem gate766 : checkedNodeGate 766 (.constant (1512:ℚ)) = true := by decide +kernel
theorem term766_correct (V : ℕ → ℝ) (h : NodeEquations V) : term766 realArithmetic V = V 766 := by
  rw [term766]
  have hh := h 766 (.constant (1512:ℚ)) gate766
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term767 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term766 A v)
private theorem gate767 : checkedNodeGate 767 (.mul 371 766) = true := by decide +kernel
theorem term767_correct (V : ℕ → ℝ) (h : NodeEquations V) : term767 realArithmetic V = V 767 := by
  rw [term767,term371_correct V h,term766_correct V h]
  exact (h 767 (.mul 371 766) gate767).symm
def term768 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term767 A v) (term355 A v)
private theorem gate768 : checkedNodeGate 768 (.mul 767 355) = true := by decide +kernel
theorem term768_correct (V : ℕ → ℝ) (h : NodeEquations V) : term768 realArithmetic V = V 768 := by
  rw [term768,term767_correct V h,term355_correct V h]
  exact (h 768 (.mul 767 355) gate768).symm
def term769 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term375 A v) (term359 A v)
private theorem gate769 : checkedNodeGate 769 (.mul 375 359) = true := by decide +kernel
theorem term769_correct (V : ℕ → ℝ) (h : NodeEquations V) : term769 realArithmetic V = V 769 := by
  rw [term769,term375_correct V h,term359_correct V h]
  exact (h 769 (.mul 375 359) gate769).symm
def term770 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term768 A v) (term769 A v)
private theorem gate770 : checkedNodeGate 770 (.add 768 769) = true := by decide +kernel
theorem term770_correct (V : ℕ → ℝ) (h : NodeEquations V) : term770 realArithmetic V = V 770 := by
  rw [term770,term768_correct V h,term769_correct V h]
  exact (h 770 (.add 768 769) gate770).symm
def term771 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term770 A v) (term126 A v)
private theorem gate771 : checkedNodeGate 771 (.mul 770 126) = true := by decide +kernel
theorem term771_correct (V : ℕ → ℝ) (h : NodeEquations V) : term771 realArithmetic V = V 771 := by
  rw [term771,term770_correct V h,term126_correct V h]
  exact (h 771 (.mul 770 126) gate771).symm
def term772 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 78
private theorem gate772 : checkedNodeGate 772 (.constant (78:ℚ)) = true := by decide +kernel
theorem term772_correct (V : ℕ → ℝ) (h : NodeEquations V) : term772 realArithmetic V = V 772 := by
  rw [term772]
  have hh := h 772 (.constant (78:ℚ)) gate772
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
end Smale7.C07
