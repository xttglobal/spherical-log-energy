/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations512
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term645 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term643 A v) (term644 A v)
private theorem gate645 : checkedNodeGate 645 (.add 643 644) = true := by decide +kernel
theorem term645_correct (V : ℕ → ℝ) (h : NodeEquations V) : term645 realArithmetic V = V 645 := by
  rw [term645,term643_correct V h,term644_correct V h]
  exact (h 645 (.add 643 644) gate645).symm
def term646 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term645 A v) (term126 A v)
private theorem gate646 : checkedNodeGate 646 (.mul 645 126) = true := by decide +kernel
theorem term646_correct (V : ℕ → ℝ) (h : NodeEquations V) : term646 realArithmetic V = V 646 := by
  rw [term646,term645_correct V h,term126_correct V h]
  exact (h 646 (.mul 645 126) gate646).symm
def term647 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term404 A v)
private theorem gate647 : checkedNodeGate 647 (.inv 404) = true := by decide +kernel
theorem term647_correct (V : ℕ → ℝ) (h : NodeEquations V) : term647 realArithmetic V = V 647 := by
  rw [term647,term404_correct V h]
  exact (h 647 (.inv 404) gate647).symm
def term648 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term646 A v) (term647 A v)
private theorem gate648 : checkedNodeGate 648 (.mul 646 647) = true := by decide +kernel
theorem term648_correct (V : ℕ → ℝ) (h : NodeEquations V) : term648 realArithmetic V = V 648 := by
  rw [term648,term646_correct V h,term647_correct V h]
  exact (h 648 (.mul 646 647) gate648).symm
def term649 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term640 A v) (term648 A v)
private theorem gate649 : checkedNodeGate 649 (.add 640 648) = true := by decide +kernel
theorem term649_correct (V : ℕ → ℝ) (h : NodeEquations V) : term649 realArithmetic V = V 649 := by
  rw [term649,term640_correct V h,term648_correct V h]
  exact (h 649 (.add 640 648) gate649).symm
def term650 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 900
private theorem gate650 : checkedNodeGate 650 (.constant (900:ℚ)) = true := by decide +kernel
theorem term650_correct (V : ℕ → ℝ) (h : NodeEquations V) : term650 realArithmetic V = V 650 := by
  rw [term650]
  have hh := h 650 (.constant (900:ℚ)) gate650
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term651 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term339 A v) (term650 A v)
private theorem gate651 : checkedNodeGate 651 (.mul 339 650) = true := by decide +kernel
theorem term651_correct (V : ℕ → ℝ) (h : NodeEquations V) : term651 realArithmetic V = V 651 := by
  rw [term651,term339_correct V h,term650_correct V h]
  exact (h 651 (.mul 339 650) gate651).symm
def term652 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term651 A v) (term339 A v)
private theorem gate652 : checkedNodeGate 652 (.mul 651 339) = true := by decide +kernel
theorem term652_correct (V : ℕ → ℝ) (h : NodeEquations V) : term652 realArithmetic V = V 652 := by
  rw [term652,term651_correct V h,term339_correct V h]
  exact (h 652 (.mul 651 339) gate652).symm
def term653 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term343 A v) (term343 A v)
private theorem gate653 : checkedNodeGate 653 (.mul 343 343) = true := by decide +kernel
theorem term653_correct (V : ℕ → ℝ) (h : NodeEquations V) : term653 realArithmetic V = V 653 := by
  rw [term653,term343_correct V h]
  exact (h 653 (.mul 343 343) gate653).symm
def term654 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term652 A v) (term653 A v)
private theorem gate654 : checkedNodeGate 654 (.add 652 653) = true := by decide +kernel
theorem term654_correct (V : ℕ → ℝ) (h : NodeEquations V) : term654 realArithmetic V = V 654 := by
  rw [term654,term652_correct V h,term653_correct V h]
  exact (h 654 (.add 652 653) gate654).symm
def term655 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term654 A v) (term95 A v)
private theorem gate655 : checkedNodeGate 655 (.mul 654 95) = true := by decide +kernel
theorem term655_correct (V : ℕ → ℝ) (h : NodeEquations V) : term655 realArithmetic V = V 655 := by
  rw [term655,term654_correct V h,term95_correct V h]
  exact (h 655 (.mul 654 95) gate655).symm
def term656 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term420 A v)
private theorem gate656 : checkedNodeGate 656 (.inv 420) = true := by decide +kernel
theorem term656_correct (V : ℕ → ℝ) (h : NodeEquations V) : term656 realArithmetic V = V 656 := by
  rw [term656,term420_correct V h]
  exact (h 656 (.inv 420) gate656).symm
def term657 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term655 A v) (term656 A v)
private theorem gate657 : checkedNodeGate 657 (.mul 655 656) = true := by decide +kernel
theorem term657_correct (V : ℕ → ℝ) (h : NodeEquations V) : term657 realArithmetic V = V 657 := by
  rw [term657,term655_correct V h,term656_correct V h]
  exact (h 657 (.mul 655 656) gate657).symm
def term658 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term649 A v) (term657 A v)
private theorem gate658 : checkedNodeGate 658 (.add 649 657) = true := by decide +kernel
theorem term658_correct (V : ℕ → ℝ) (h : NodeEquations V) : term658 realArithmetic V = V 658 := by
  rw [term658,term649_correct V h,term657_correct V h]
  exact (h 658 (.add 649 657) gate658).symm
def term659 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term452 A v)
private theorem gate659 : checkedNodeGate 659 (.mul 355 452) = true := by decide +kernel
theorem term659_correct (V : ℕ → ℝ) (h : NodeEquations V) : term659 realArithmetic V = V 659 := by
  rw [term659,term355_correct V h,term452_correct V h]
  exact (h 659 (.mul 355 452) gate659).symm
def term660 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term659 A v) (term467 A v)
private theorem gate660 : checkedNodeGate 660 (.mul 659 467) = true := by decide +kernel
theorem term660_correct (V : ℕ → ℝ) (h : NodeEquations V) : term660 realArithmetic V = V 660 := by
  rw [term660,term659_correct V h,term467_correct V h]
  exact (h 660 (.mul 659 467) gate660).symm
def term661 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term359 A v) (term480 A v)
private theorem gate661 : checkedNodeGate 661 (.mul 359 480) = true := by decide +kernel
theorem term661_correct (V : ℕ → ℝ) (h : NodeEquations V) : term661 realArithmetic V = V 661 := by
  rw [term661,term359_correct V h,term480_correct V h]
  exact (h 661 (.mul 359 480) gate661).symm
def term662 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term660 A v) (term661 A v)
private theorem gate662 : checkedNodeGate 662 (.add 660 661) = true := by decide +kernel
theorem term662_correct (V : ℕ → ℝ) (h : NodeEquations V) : term662 realArithmetic V = V 662 := by
  rw [term662,term660_correct V h,term661_correct V h]
  exact (h 662 (.add 660 661) gate662).symm
def term663 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term662 A v) (term126 A v)
private theorem gate663 : checkedNodeGate 663 (.mul 662 126) = true := by decide +kernel
theorem term663_correct (V : ℕ → ℝ) (h : NodeEquations V) : term663 realArithmetic V = V 663 := by
  rw [term663,term662_correct V h,term126_correct V h]
  exact (h 663 (.mul 662 126) gate663).symm
def term664 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 38
private theorem gate664 : checkedNodeGate 664 (.constant (38:ℚ)) = true := by decide +kernel
theorem term664_correct (V : ℕ → ℝ) (h : NodeEquations V) : term664 realArithmetic V = V 664 := by
  rw [term664]
  have hh := h 664 (.constant (38:ℚ)) gate664
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term665 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term664 A v)
private theorem gate665 : checkedNodeGate 665 (.inv 664) = true := by decide +kernel
theorem term665_correct (V : ℕ → ℝ) (h : NodeEquations V) : term665 realArithmetic V = V 665 := by
  rw [term665,term664_correct V h]
  exact (h 665 (.inv 664) gate665).symm
def term666 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term663 A v) (term665 A v)
private theorem gate666 : checkedNodeGate 666 (.mul 663 665) = true := by decide +kernel
theorem term666_correct (V : ℕ → ℝ) (h : NodeEquations V) : term666 realArithmetic V = V 666 := by
  rw [term666,term663_correct V h,term665_correct V h]
  exact (h 666 (.mul 663 665) gate666).symm
def term667 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term658 A v) (term666 A v)
private theorem gate667 : checkedNodeGate 667 (.add 658 666) = true := by decide +kernel
theorem term667_correct (V : ℕ → ℝ) (h : NodeEquations V) : term667 realArithmetic V = V 667 := by
  rw [term667,term658_correct V h,term666_correct V h]
  exact (h 667 (.add 658 666) gate667).symm
def term668 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term548 A v)
private theorem gate668 : checkedNodeGate 668 (.mul 355 548) = true := by decide +kernel
theorem term668_correct (V : ℕ → ℝ) (h : NodeEquations V) : term668 realArithmetic V = V 668 := by
  rw [term668,term355_correct V h,term548_correct V h]
  exact (h 668 (.mul 355 548) gate668).symm
def term669 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term668 A v) (term275 A v)
private theorem gate669 : checkedNodeGate 669 (.mul 668 275) = true := by decide +kernel
theorem term669_correct (V : ℕ → ℝ) (h : NodeEquations V) : term669 realArithmetic V = V 669 := by
  rw [term669,term668_correct V h,term275_correct V h]
  exact (h 669 (.mul 668 275) gate669).symm
def term670 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term359 A v) (term279 A v)
private theorem gate670 : checkedNodeGate 670 (.mul 359 279) = true := by decide +kernel
theorem term670_correct (V : ℕ → ℝ) (h : NodeEquations V) : term670 realArithmetic V = V 670 := by
  rw [term670,term359_correct V h,term279_correct V h]
  exact (h 670 (.mul 359 279) gate670).symm
def term671 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term669 A v) (term670 A v)
private theorem gate671 : checkedNodeGate 671 (.add 669 670) = true := by decide +kernel
theorem term671_correct (V : ℕ → ℝ) (h : NodeEquations V) : term671 realArithmetic V = V 671 := by
  rw [term671,term669_correct V h,term670_correct V h]
  exact (h 671 (.add 669 670) gate671).symm
def term672 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term671 A v) (term126 A v)
private theorem gate672 : checkedNodeGate 672 (.mul 671 126) = true := by decide +kernel
theorem term672_correct (V : ℕ → ℝ) (h : NodeEquations V) : term672 realArithmetic V = V 672 := by
  rw [term672,term671_correct V h,term126_correct V h]
  exact (h 672 (.mul 671 126) gate672).symm
def term673 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term672 A v) (term596 A v)
private theorem gate673 : checkedNodeGate 673 (.mul 672 596) = true := by decide +kernel
theorem term673_correct (V : ℕ → ℝ) (h : NodeEquations V) : term673 realArithmetic V = V 673 := by
  rw [term673,term672_correct V h,term596_correct V h]
  exact (h 673 (.mul 672 596) gate673).symm
def term674 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term667 A v) (term673 A v)
private theorem gate674 : checkedNodeGate 674 (.add 667 673) = true := by decide +kernel
theorem term674_correct (V : ℕ → ℝ) (h : NodeEquations V) : term674 realArithmetic V = V 674 := by
  rw [term674,term667_correct V h,term673_correct V h]
  exact (h 674 (.add 667 673) gate674).symm
def term675 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term590 A v)
private theorem gate675 : checkedNodeGate 675 (.mul 355 590) = true := by decide +kernel
theorem term675_correct (V : ℕ → ℝ) (h : NodeEquations V) : term675 realArithmetic V = V 675 := by
  rw [term675,term355_correct V h,term590_correct V h]
  exact (h 675 (.mul 355 590) gate675).symm
def term676 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term675 A v) (term292 A v)
private theorem gate676 : checkedNodeGate 676 (.mul 675 292) = true := by decide +kernel
theorem term676_correct (V : ℕ → ℝ) (h : NodeEquations V) : term676 realArithmetic V = V 676 := by
  rw [term676,term675_correct V h,term292_correct V h]
  exact (h 676 (.mul 675 292) gate676).symm
def term677 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term359 A v) (term295 A v)
private theorem gate677 : checkedNodeGate 677 (.mul 359 295) = true := by decide +kernel
theorem term677_correct (V : ℕ → ℝ) (h : NodeEquations V) : term677 realArithmetic V = V 677 := by
  rw [term677,term359_correct V h,term295_correct V h]
  exact (h 677 (.mul 359 295) gate677).symm
def term678 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term676 A v) (term677 A v)
private theorem gate678 : checkedNodeGate 678 (.add 676 677) = true := by decide +kernel
theorem term678_correct (V : ℕ → ℝ) (h : NodeEquations V) : term678 realArithmetic V = V 678 := by
  rw [term678,term676_correct V h,term677_correct V h]
  exact (h 678 (.add 676 677) gate678).symm
def term679 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term678 A v) (term126 A v)
private theorem gate679 : checkedNodeGate 679 (.mul 678 126) = true := by decide +kernel
theorem term679_correct (V : ℕ → ℝ) (h : NodeEquations V) : term679 realArithmetic V = V 679 := by
  rw [term679,term678_correct V h,term126_correct V h]
  exact (h 679 (.mul 678 126) gate679).symm
def term680 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term679 A v) (term605 A v)
private theorem gate680 : checkedNodeGate 680 (.mul 679 605) = true := by decide +kernel
theorem term680_correct (V : ℕ → ℝ) (h : NodeEquations V) : term680 realArithmetic V = V 680 := by
  rw [term680,term679_correct V h,term605_correct V h]
  exact (h 680 (.mul 679 605) gate680).symm
def term681 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term674 A v) (term680 A v)
private theorem gate681 : checkedNodeGate 681 (.add 674 680) = true := by decide +kernel
theorem term681_correct (V : ℕ → ℝ) (h : NodeEquations V) : term681 realArithmetic V = V 681 := by
  rw [term681,term674_correct V h,term680_correct V h]
  exact (h 681 (.add 674 680) gate681).symm
def term682 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 648
private theorem gate682 : checkedNodeGate 682 (.constant (648:ℚ)) = true := by decide +kernel
theorem term682_correct (V : ℕ → ℝ) (h : NodeEquations V) : term682 realArithmetic V = V 682 := by
  rw [term682]
  have hh := h 682 (.constant (648:ℚ)) gate682
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term683 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term682 A v)
private theorem gate683 : checkedNodeGate 683 (.mul 355 682) = true := by decide +kernel
theorem term683_correct (V : ℕ → ℝ) (h : NodeEquations V) : term683 realArithmetic V = V 683 := by
  rw [term683,term355_correct V h,term682_correct V h]
  exact (h 683 (.mul 355 682) gate683).symm
def term684 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term683 A v) (term307 A v)
private theorem gate684 : checkedNodeGate 684 (.mul 683 307) = true := by decide +kernel
theorem term684_correct (V : ℕ → ℝ) (h : NodeEquations V) : term684 realArithmetic V = V 684 := by
  rw [term684,term683_correct V h,term307_correct V h]
  exact (h 684 (.mul 683 307) gate684).symm
def term685 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term359 A v) (term311 A v)
private theorem gate685 : checkedNodeGate 685 (.mul 359 311) = true := by decide +kernel
theorem term685_correct (V : ℕ → ℝ) (h : NodeEquations V) : term685 realArithmetic V = V 685 := by
  rw [term685,term359_correct V h,term311_correct V h]
  exact (h 685 (.mul 359 311) gate685).symm
def term686 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term684 A v) (term685 A v)
private theorem gate686 : checkedNodeGate 686 (.add 684 685) = true := by decide +kernel
theorem term686_correct (V : ℕ → ℝ) (h : NodeEquations V) : term686 realArithmetic V = V 686 := by
  rw [term686,term684_correct V h,term685_correct V h]
  exact (h 686 (.add 684 685) gate686).symm
def term687 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term686 A v) (term126 A v)
private theorem gate687 : checkedNodeGate 687 (.mul 686 126) = true := by decide +kernel
theorem term687_correct (V : ℕ → ℝ) (h : NodeEquations V) : term687 realArithmetic V = V 687 := by
  rw [term687,term686_correct V h,term126_correct V h]
  exact (h 687 (.mul 686 126) gate687).symm
def term688 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term687 A v) (term647 A v)
private theorem gate688 : checkedNodeGate 688 (.mul 687 647) = true := by decide +kernel
theorem term688_correct (V : ℕ → ℝ) (h : NodeEquations V) : term688 realArithmetic V = V 688 := by
  rw [term688,term687_correct V h,term647_correct V h]
  exact (h 688 (.mul 687 647) gate688).symm
def term689 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term681 A v) (term688 A v)
private theorem gate689 : checkedNodeGate 689 (.add 681 688) = true := by decide +kernel
theorem term689_correct (V : ℕ → ℝ) (h : NodeEquations V) : term689 realArithmetic V = V 689 := by
  rw [term689,term681_correct V h,term688_correct V h]
  exact (h 689 (.add 681 688) gate689).symm
def term690 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 864
private theorem gate690 : checkedNodeGate 690 (.constant (864:ℚ)) = true := by decide +kernel
theorem term690_correct (V : ℕ → ℝ) (h : NodeEquations V) : term690 realArithmetic V = V 690 := by
  rw [term690]
  have hh := h 690 (.constant (864:ℚ)) gate690
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term691 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term690 A v)
private theorem gate691 : checkedNodeGate 691 (.mul 355 690) = true := by decide +kernel
theorem term691_correct (V : ℕ → ℝ) (h : NodeEquations V) : term691 realArithmetic V = V 691 := by
  rw [term691,term355_correct V h,term690_correct V h]
  exact (h 691 (.mul 355 690) gate691).symm
def term692 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term691 A v) (term323 A v)
private theorem gate692 : checkedNodeGate 692 (.mul 691 323) = true := by decide +kernel
theorem term692_correct (V : ℕ → ℝ) (h : NodeEquations V) : term692 realArithmetic V = V 692 := by
  rw [term692,term691_correct V h,term323_correct V h]
  exact (h 692 (.mul 691 323) gate692).symm
def term693 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term359 A v) (term327 A v)
private theorem gate693 : checkedNodeGate 693 (.mul 359 327) = true := by decide +kernel
theorem term693_correct (V : ℕ → ℝ) (h : NodeEquations V) : term693 realArithmetic V = V 693 := by
  rw [term693,term359_correct V h,term327_correct V h]
  exact (h 693 (.mul 359 327) gate693).symm
def term694 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term692 A v) (term693 A v)
private theorem gate694 : checkedNodeGate 694 (.add 692 693) = true := by decide +kernel
theorem term694_correct (V : ℕ → ℝ) (h : NodeEquations V) : term694 realArithmetic V = V 694 := by
  rw [term694,term692_correct V h,term693_correct V h]
  exact (h 694 (.add 692 693) gate694).symm
def term695 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term694 A v) (term126 A v)
private theorem gate695 : checkedNodeGate 695 (.mul 694 126) = true := by decide +kernel
theorem term695_correct (V : ℕ → ℝ) (h : NodeEquations V) : term695 realArithmetic V = V 695 := by
  rw [term695,term694_correct V h,term126_correct V h]
  exact (h 695 (.mul 694 126) gate695).symm
def term696 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term695 A v) (term656 A v)
private theorem gate696 : checkedNodeGate 696 (.mul 695 656) = true := by decide +kernel
theorem term696_correct (V : ℕ → ℝ) (h : NodeEquations V) : term696 realArithmetic V = V 696 := by
  rw [term696,term695_correct V h,term656_correct V h]
  exact (h 696 (.mul 695 656) gate696).symm
def term697 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term689 A v) (term696 A v)
private theorem gate697 : checkedNodeGate 697 (.add 689 696) = true := by decide +kernel
theorem term697_correct (V : ℕ → ℝ) (h : NodeEquations V) : term697 realArithmetic V = V 697 := by
  rw [term697,term689_correct V h,term696_correct V h]
  exact (h 697 (.add 689 696) gate697).symm
def term698 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1080
private theorem gate698 : checkedNodeGate 698 (.constant (1080:ℚ)) = true := by decide +kernel
theorem term698_correct (V : ℕ → ℝ) (h : NodeEquations V) : term698 realArithmetic V = V 698 := by
  rw [term698]
  have hh := h 698 (.constant (1080:ℚ)) gate698
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term699 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term698 A v)
private theorem gate699 : checkedNodeGate 699 (.mul 355 698) = true := by decide +kernel
theorem term699_correct (V : ℕ → ℝ) (h : NodeEquations V) : term699 realArithmetic V = V 699 := by
  rw [term699,term355_correct V h,term698_correct V h]
  exact (h 699 (.mul 355 698) gate699).symm
def term700 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term699 A v) (term339 A v)
private theorem gate700 : checkedNodeGate 700 (.mul 699 339) = true := by decide +kernel
theorem term700_correct (V : ℕ → ℝ) (h : NodeEquations V) : term700 realArithmetic V = V 700 := by
  rw [term700,term699_correct V h,term339_correct V h]
  exact (h 700 (.mul 699 339) gate700).symm
def term701 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term359 A v) (term343 A v)
private theorem gate701 : checkedNodeGate 701 (.mul 359 343) = true := by decide +kernel
theorem term701_correct (V : ℕ → ℝ) (h : NodeEquations V) : term701 realArithmetic V = V 701 := by
  rw [term701,term359_correct V h,term343_correct V h]
  exact (h 701 (.mul 359 343) gate701).symm
def term702 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term700 A v) (term701 A v)
private theorem gate702 : checkedNodeGate 702 (.add 700 701) = true := by decide +kernel
theorem term702_correct (V : ℕ → ℝ) (h : NodeEquations V) : term702 realArithmetic V = V 702 := by
  rw [term702,term700_correct V h,term701_correct V h]
  exact (h 702 (.add 700 701) gate702).symm
def term703 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term702 A v) (term126 A v)
private theorem gate703 : checkedNodeGate 703 (.mul 702 126) = true := by decide +kernel
theorem term703_correct (V : ℕ → ℝ) (h : NodeEquations V) : term703 realArithmetic V = V 703 := by
  rw [term703,term702_correct V h,term126_correct V h]
  exact (h 703 (.mul 702 126) gate703).symm
def term704 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term436 A v)
private theorem gate704 : checkedNodeGate 704 (.inv 436) = true := by decide +kernel
theorem term704_correct (V : ℕ → ℝ) (h : NodeEquations V) : term704 realArithmetic V = V 704 := by
  rw [term704,term436_correct V h]
  exact (h 704 (.inv 436) gate704).symm
def term705 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term703 A v) (term704 A v)
private theorem gate705 : checkedNodeGate 705 (.mul 703 704) = true := by decide +kernel
theorem term705_correct (V : ℕ → ℝ) (h : NodeEquations V) : term705 realArithmetic V = V 705 := by
  rw [term705,term703_correct V h,term704_correct V h]
  exact (h 705 (.mul 703 704) gate705).symm
def term706 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term697 A v) (term705 A v)
private theorem gate706 : checkedNodeGate 706 (.add 697 705) = true := by decide +kernel
theorem term706_correct (V : ℕ → ℝ) (h : NodeEquations V) : term706 realArithmetic V = V 706 := by
  rw [term706,term697_correct V h,term705_correct V h]
  exact (h 706 (.add 697 705) gate706).symm
def term707 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 1296
private theorem gate707 : checkedNodeGate 707 (.constant (1296:ℚ)) = true := by decide +kernel
theorem term707_correct (V : ℕ → ℝ) (h : NodeEquations V) : term707 realArithmetic V = V 707 := by
  rw [term707]
  have hh := h 707 (.constant (1296:ℚ)) gate707
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term708 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term707 A v)
private theorem gate708 : checkedNodeGate 708 (.mul 355 707) = true := by decide +kernel
theorem term708_correct (V : ℕ → ℝ) (h : NodeEquations V) : term708 realArithmetic V = V 708 := by
  rw [term708,term355_correct V h,term707_correct V h]
  exact (h 708 (.mul 355 707) gate708).symm
end Smale7.C07
