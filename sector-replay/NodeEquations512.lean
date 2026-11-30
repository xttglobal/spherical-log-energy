/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations448
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term581 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term574 A v) (term580 A v)
private theorem gate581 : checkedNodeGate 581 (.add 574 580) = true := by decide +kernel
theorem term581_correct (V : ℕ → ℝ) (h : NodeEquations V) : term581 realArithmetic V = V 581 := by
  rw [term581,term574_correct V h,term580_correct V h]
  exact (h 581 (.add 574 580) gate581).symm
def term582 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 288
private theorem gate582 : checkedNodeGate 582 (.constant (288:ℚ)) = true := by decide +kernel
theorem term582_correct (V : ℕ → ℝ) (h : NodeEquations V) : term582 realArithmetic V = V 582 := by
  rw [term582]
  have hh := h 582 (.constant (288:ℚ)) gate582
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term583 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term323 A v) (term582 A v)
private theorem gate583 : checkedNodeGate 583 (.mul 323 582) = true := by decide +kernel
theorem term583_correct (V : ℕ → ℝ) (h : NodeEquations V) : term583 realArithmetic V = V 583 := by
  rw [term583,term323_correct V h,term582_correct V h]
  exact (h 583 (.mul 323 582) gate583).symm
def term584 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term583 A v) (term292 A v)
private theorem gate584 : checkedNodeGate 584 (.mul 583 292) = true := by decide +kernel
theorem term584_correct (V : ℕ → ℝ) (h : NodeEquations V) : term584 realArithmetic V = V 584 := by
  rw [term584,term583_correct V h,term292_correct V h]
  exact (h 584 (.mul 583 292) gate584).symm
def term585 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term327 A v) (term295 A v)
private theorem gate585 : checkedNodeGate 585 (.mul 327 295) = true := by decide +kernel
theorem term585_correct (V : ℕ → ℝ) (h : NodeEquations V) : term585 realArithmetic V = V 585 := by
  rw [term585,term327_correct V h,term295_correct V h]
  exact (h 585 (.mul 327 295) gate585).symm
def term586 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term584 A v) (term585 A v)
private theorem gate586 : checkedNodeGate 586 (.add 584 585) = true := by decide +kernel
theorem term586_correct (V : ℕ → ℝ) (h : NodeEquations V) : term586 realArithmetic V = V 586 := by
  rw [term586,term584_correct V h,term585_correct V h]
  exact (h 586 (.add 584 585) gate586).symm
def term587 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term586 A v) (term126 A v)
private theorem gate587 : checkedNodeGate 587 (.mul 586 126) = true := by decide +kernel
theorem term587_correct (V : ℕ → ℝ) (h : NodeEquations V) : term587 realArithmetic V = V 587 := by
  rw [term587,term586_correct V h,term126_correct V h]
  exact (h 587 (.mul 586 126) gate587).symm
def term588 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term587 A v) (term563 A v)
private theorem gate588 : checkedNodeGate 588 (.mul 587 563) = true := by decide +kernel
theorem term588_correct (V : ℕ → ℝ) (h : NodeEquations V) : term588 realArithmetic V = V 588 := by
  rw [term588,term587_correct V h,term563_correct V h]
  exact (h 588 (.mul 587 563) gate588).symm
def term589 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term581 A v) (term588 A v)
private theorem gate589 : checkedNodeGate 589 (.add 581 588) = true := by decide +kernel
theorem term589_correct (V : ℕ → ℝ) (h : NodeEquations V) : term589 realArithmetic V = V 589 := by
  rw [term589,term581_correct V h,term588_correct V h]
  exact (h 589 (.add 581 588) gate589).symm
def term590 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 432
private theorem gate590 : checkedNodeGate 590 (.constant (432:ℚ)) = true := by decide +kernel
theorem term590_correct (V : ℕ → ℝ) (h : NodeEquations V) : term590 realArithmetic V = V 590 := by
  rw [term590]
  have hh := h 590 (.constant (432:ℚ)) gate590
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term591 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term323 A v) (term590 A v)
private theorem gate591 : checkedNodeGate 591 (.mul 323 590) = true := by decide +kernel
theorem term591_correct (V : ℕ → ℝ) (h : NodeEquations V) : term591 realArithmetic V = V 591 := by
  rw [term591,term323_correct V h,term590_correct V h]
  exact (h 591 (.mul 323 590) gate591).symm
def term592 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term591 A v) (term307 A v)
private theorem gate592 : checkedNodeGate 592 (.mul 591 307) = true := by decide +kernel
theorem term592_correct (V : ℕ → ℝ) (h : NodeEquations V) : term592 realArithmetic V = V 592 := by
  rw [term592,term591_correct V h,term307_correct V h]
  exact (h 592 (.mul 591 307) gate592).symm
def term593 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term327 A v) (term311 A v)
private theorem gate593 : checkedNodeGate 593 (.mul 327 311) = true := by decide +kernel
theorem term593_correct (V : ℕ → ℝ) (h : NodeEquations V) : term593 realArithmetic V = V 593 := by
  rw [term593,term327_correct V h,term311_correct V h]
  exact (h 593 (.mul 327 311) gate593).symm
def term594 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term592 A v) (term593 A v)
private theorem gate594 : checkedNodeGate 594 (.add 592 593) = true := by decide +kernel
theorem term594_correct (V : ℕ → ℝ) (h : NodeEquations V) : term594 realArithmetic V = V 594 := by
  rw [term594,term592_correct V h,term593_correct V h]
  exact (h 594 (.add 592 593) gate594).symm
def term595 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term594 A v) (term126 A v)
private theorem gate595 : checkedNodeGate 595 (.mul 594 126) = true := by decide +kernel
theorem term595_correct (V : ℕ → ℝ) (h : NodeEquations V) : term595 realArithmetic V = V 595 := by
  rw [term595,term594_correct V h,term126_correct V h]
  exact (h 595 (.mul 594 126) gate595).symm
def term596 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term372 A v)
private theorem gate596 : checkedNodeGate 596 (.inv 372) = true := by decide +kernel
theorem term596_correct (V : ℕ → ℝ) (h : NodeEquations V) : term596 realArithmetic V = V 596 := by
  rw [term596,term372_correct V h]
  exact (h 596 (.inv 372) gate596).symm
def term597 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term595 A v) (term596 A v)
private theorem gate597 : checkedNodeGate 597 (.mul 595 596) = true := by decide +kernel
theorem term597_correct (V : ℕ → ℝ) (h : NodeEquations V) : term597 realArithmetic V = V 597 := by
  rw [term597,term595_correct V h,term596_correct V h]
  exact (h 597 (.mul 595 596) gate597).symm
def term598 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term589 A v) (term597 A v)
private theorem gate598 : checkedNodeGate 598 (.add 589 597) = true := by decide +kernel
theorem term598_correct (V : ℕ → ℝ) (h : NodeEquations V) : term598 realArithmetic V = V 598 := by
  rw [term598,term589_correct V h,term597_correct V h]
  exact (h 598 (.add 589 597) gate598).symm
def term599 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 576
private theorem gate599 : checkedNodeGate 599 (.constant (576:ℚ)) = true := by decide +kernel
theorem term599_correct (V : ℕ → ℝ) (h : NodeEquations V) : term599 realArithmetic V = V 599 := by
  rw [term599]
  have hh := h 599 (.constant (576:ℚ)) gate599
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term600 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term323 A v) (term599 A v)
private theorem gate600 : checkedNodeGate 600 (.mul 323 599) = true := by decide +kernel
theorem term600_correct (V : ℕ → ℝ) (h : NodeEquations V) : term600 realArithmetic V = V 600 := by
  rw [term600,term323_correct V h,term599_correct V h]
  exact (h 600 (.mul 323 599) gate600).symm
def term601 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term600 A v) (term323 A v)
private theorem gate601 : checkedNodeGate 601 (.mul 600 323) = true := by decide +kernel
theorem term601_correct (V : ℕ → ℝ) (h : NodeEquations V) : term601 realArithmetic V = V 601 := by
  rw [term601,term600_correct V h,term323_correct V h]
  exact (h 601 (.mul 600 323) gate601).symm
def term602 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term327 A v) (term327 A v)
private theorem gate602 : checkedNodeGate 602 (.mul 327 327) = true := by decide +kernel
theorem term602_correct (V : ℕ → ℝ) (h : NodeEquations V) : term602 realArithmetic V = V 602 := by
  rw [term602,term327_correct V h]
  exact (h 602 (.mul 327 327) gate602).symm
def term603 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term601 A v) (term602 A v)
private theorem gate603 : checkedNodeGate 603 (.add 601 602) = true := by decide +kernel
theorem term603_correct (V : ℕ → ℝ) (h : NodeEquations V) : term603 realArithmetic V = V 603 := by
  rw [term603,term601_correct V h,term602_correct V h]
  exact (h 603 (.add 601 602) gate603).symm
def term604 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term603 A v) (term95 A v)
private theorem gate604 : checkedNodeGate 604 (.mul 603 95) = true := by decide +kernel
theorem term604_correct (V : ℕ → ℝ) (h : NodeEquations V) : term604 realArithmetic V = V 604 := by
  rw [term604,term603_correct V h,term95_correct V h]
  exact (h 604 (.mul 603 95) gate604).symm
def term605 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term388 A v)
private theorem gate605 : checkedNodeGate 605 (.inv 388) = true := by decide +kernel
theorem term605_correct (V : ℕ → ℝ) (h : NodeEquations V) : term605 realArithmetic V = V 605 := by
  rw [term605,term388_correct V h]
  exact (h 605 (.inv 388) gate605).symm
def term606 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term604 A v) (term605 A v)
private theorem gate606 : checkedNodeGate 606 (.mul 604 605) = true := by decide +kernel
theorem term606_correct (V : ℕ → ℝ) (h : NodeEquations V) : term606 realArithmetic V = V 606 := by
  rw [term606,term604_correct V h,term605_correct V h]
  exact (h 606 (.mul 604 605) gate606).symm
def term607 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term598 A v) (term606 A v)
private theorem gate607 : checkedNodeGate 607 (.add 598 606) = true := by decide +kernel
theorem term607_correct (V : ℕ → ℝ) (h : NodeEquations V) : term607 realArithmetic V = V 607 := by
  rw [term607,term598_correct V h,term606_correct V h]
  exact (h 607 (.add 598 606) gate607).symm
def term608 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term339 A v) (term420 A v)
private theorem gate608 : checkedNodeGate 608 (.mul 339 420) = true := by decide +kernel
theorem term608_correct (V : ℕ → ℝ) (h : NodeEquations V) : term608 realArithmetic V = V 608 := by
  rw [term608,term339_correct V h,term420_correct V h]
  exact (h 608 (.mul 339 420) gate608).symm
def term609 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term608 A v) (term467 A v)
private theorem gate609 : checkedNodeGate 609 (.mul 608 467) = true := by decide +kernel
theorem term609_correct (V : ℕ → ℝ) (h : NodeEquations V) : term609 realArithmetic V = V 609 := by
  rw [term609,term608_correct V h,term467_correct V h]
  exact (h 609 (.mul 608 467) gate609).symm
def term610 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term343 A v) (term480 A v)
private theorem gate610 : checkedNodeGate 610 (.mul 343 480) = true := by decide +kernel
theorem term610_correct (V : ℕ → ℝ) (h : NodeEquations V) : term610 realArithmetic V = V 610 := by
  rw [term610,term343_correct V h,term480_correct V h]
  exact (h 610 (.mul 343 480) gate610).symm
def term611 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term609 A v) (term610 A v)
private theorem gate611 : checkedNodeGate 611 (.add 609 610) = true := by decide +kernel
theorem term611_correct (V : ℕ → ℝ) (h : NodeEquations V) : term611 realArithmetic V = V 611 := by
  rw [term611,term609_correct V h,term610_correct V h]
  exact (h 611 (.add 609 610) gate611).symm
def term612 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term611 A v) (term126 A v)
private theorem gate612 : checkedNodeGate 612 (.mul 611 126) = true := by decide +kernel
theorem term612_correct (V : ℕ → ℝ) (h : NodeEquations V) : term612 realArithmetic V = V 612 := by
  rw [term612,term611_correct V h,term126_correct V h]
  exact (h 612 (.mul 611 126) gate612).symm
def term613 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 32
private theorem gate613 : checkedNodeGate 613 (.constant (32:ℚ)) = true := by decide +kernel
theorem term613_correct (V : ℕ → ℝ) (h : NodeEquations V) : term613 realArithmetic V = V 613 := by
  rw [term613]
  have hh := h 613 (.constant (32:ℚ)) gate613
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term614 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term613 A v)
private theorem gate614 : checkedNodeGate 614 (.inv 613) = true := by decide +kernel
theorem term614_correct (V : ℕ → ℝ) (h : NodeEquations V) : term614 realArithmetic V = V 614 := by
  rw [term614,term613_correct V h]
  exact (h 614 (.inv 613) gate614).symm
def term615 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term612 A v) (term614 A v)
private theorem gate615 : checkedNodeGate 615 (.mul 612 614) = true := by decide +kernel
theorem term615_correct (V : ℕ → ℝ) (h : NodeEquations V) : term615 realArithmetic V = V 615 := by
  rw [term615,term612_correct V h,term614_correct V h]
  exact (h 615 (.mul 612 614) gate615).symm
def term616 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term607 A v) (term615 A v)
private theorem gate616 : checkedNodeGate 616 (.add 607 615) = true := by decide +kernel
theorem term616_correct (V : ℕ → ℝ) (h : NodeEquations V) : term616 realArithmetic V = V 616 := by
  rw [term616,term607_correct V h,term615_correct V h]
  exact (h 616 (.add 607 615) gate616).symm
def term617 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 180
private theorem gate617 : checkedNodeGate 617 (.constant (180:ℚ)) = true := by decide +kernel
theorem term617_correct (V : ℕ → ℝ) (h : NodeEquations V) : term617 realArithmetic V = V 617 := by
  rw [term617]
  have hh := h 617 (.constant (180:ℚ)) gate617
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term618 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term339 A v) (term617 A v)
private theorem gate618 : checkedNodeGate 618 (.mul 339 617) = true := by decide +kernel
theorem term618_correct (V : ℕ → ℝ) (h : NodeEquations V) : term618 realArithmetic V = V 618 := by
  rw [term618,term339_correct V h,term617_correct V h]
  exact (h 618 (.mul 339 617) gate618).symm
def term619 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term618 A v) (term275 A v)
private theorem gate619 : checkedNodeGate 619 (.mul 618 275) = true := by decide +kernel
theorem term619_correct (V : ℕ → ℝ) (h : NodeEquations V) : term619 realArithmetic V = V 619 := by
  rw [term619,term618_correct V h,term275_correct V h]
  exact (h 619 (.mul 618 275) gate619).symm
def term620 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term343 A v) (term279 A v)
private theorem gate620 : checkedNodeGate 620 (.mul 343 279) = true := by decide +kernel
theorem term620_correct (V : ℕ → ℝ) (h : NodeEquations V) : term620 realArithmetic V = V 620 := by
  rw [term620,term343_correct V h,term279_correct V h]
  exact (h 620 (.mul 343 279) gate620).symm
def term621 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term619 A v) (term620 A v)
private theorem gate621 : checkedNodeGate 621 (.add 619 620) = true := by decide +kernel
theorem term621_correct (V : ℕ → ℝ) (h : NodeEquations V) : term621 realArithmetic V = V 621 := by
  rw [term621,term619_correct V h,term620_correct V h]
  exact (h 621 (.add 619 620) gate621).symm
def term622 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term621 A v) (term126 A v)
private theorem gate622 : checkedNodeGate 622 (.mul 621 126) = true := by decide +kernel
theorem term622_correct (V : ℕ → ℝ) (h : NodeEquations V) : term622 realArithmetic V = V 622 := by
  rw [term622,term621_correct V h,term126_correct V h]
  exact (h 622 (.mul 621 126) gate622).symm
def term623 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term622 A v) (term563 A v)
private theorem gate623 : checkedNodeGate 623 (.mul 622 563) = true := by decide +kernel
theorem term623_correct (V : ℕ → ℝ) (h : NodeEquations V) : term623 realArithmetic V = V 623 := by
  rw [term623,term622_correct V h,term563_correct V h]
  exact (h 623 (.mul 622 563) gate623).symm
def term624 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term616 A v) (term623 A v)
private theorem gate624 : checkedNodeGate 624 (.add 616 623) = true := by decide +kernel
theorem term624_correct (V : ℕ → ℝ) (h : NodeEquations V) : term624 realArithmetic V = V 624 := by
  rw [term624,term616_correct V h,term623_correct V h]
  exact (h 624 (.add 616 623) gate624).symm
def term625 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 360
private theorem gate625 : checkedNodeGate 625 (.constant (360:ℚ)) = true := by decide +kernel
theorem term625_correct (V : ℕ → ℝ) (h : NodeEquations V) : term625 realArithmetic V = V 625 := by
  rw [term625]
  have hh := h 625 (.constant (360:ℚ)) gate625
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term626 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term339 A v) (term625 A v)
private theorem gate626 : checkedNodeGate 626 (.mul 339 625) = true := by decide +kernel
theorem term626_correct (V : ℕ → ℝ) (h : NodeEquations V) : term626 realArithmetic V = V 626 := by
  rw [term626,term339_correct V h,term625_correct V h]
  exact (h 626 (.mul 339 625) gate626).symm
def term627 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term626 A v) (term292 A v)
private theorem gate627 : checkedNodeGate 627 (.mul 626 292) = true := by decide +kernel
theorem term627_correct (V : ℕ → ℝ) (h : NodeEquations V) : term627 realArithmetic V = V 627 := by
  rw [term627,term626_correct V h,term292_correct V h]
  exact (h 627 (.mul 626 292) gate627).symm
def term628 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term343 A v) (term295 A v)
private theorem gate628 : checkedNodeGate 628 (.mul 343 295) = true := by decide +kernel
theorem term628_correct (V : ℕ → ℝ) (h : NodeEquations V) : term628 realArithmetic V = V 628 := by
  rw [term628,term343_correct V h,term295_correct V h]
  exact (h 628 (.mul 343 295) gate628).symm
def term629 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term627 A v) (term628 A v)
private theorem gate629 : checkedNodeGate 629 (.add 627 628) = true := by decide +kernel
theorem term629_correct (V : ℕ → ℝ) (h : NodeEquations V) : term629 realArithmetic V = V 629 := by
  rw [term629,term627_correct V h,term628_correct V h]
  exact (h 629 (.add 627 628) gate629).symm
def term630 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term629 A v) (term126 A v)
private theorem gate630 : checkedNodeGate 630 (.mul 629 126) = true := by decide +kernel
theorem term630_correct (V : ℕ → ℝ) (h : NodeEquations V) : term630 realArithmetic V = V 630 := by
  rw [term630,term629_correct V h,term126_correct V h]
  exact (h 630 (.mul 629 126) gate630).symm
def term631 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term630 A v) (term596 A v)
private theorem gate631 : checkedNodeGate 631 (.mul 630 596) = true := by decide +kernel
theorem term631_correct (V : ℕ → ℝ) (h : NodeEquations V) : term631 realArithmetic V = V 631 := by
  rw [term631,term630_correct V h,term596_correct V h]
  exact (h 631 (.mul 630 596) gate631).symm
def term632 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term624 A v) (term631 A v)
private theorem gate632 : checkedNodeGate 632 (.add 624 631) = true := by decide +kernel
theorem term632_correct (V : ℕ → ℝ) (h : NodeEquations V) : term632 realArithmetic V = V 632 := by
  rw [term632,term624_correct V h,term631_correct V h]
  exact (h 632 (.add 624 631) gate632).symm
def term633 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 540
private theorem gate633 : checkedNodeGate 633 (.constant (540:ℚ)) = true := by decide +kernel
theorem term633_correct (V : ℕ → ℝ) (h : NodeEquations V) : term633 realArithmetic V = V 633 := by
  rw [term633]
  have hh := h 633 (.constant (540:ℚ)) gate633
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term634 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term339 A v) (term633 A v)
private theorem gate634 : checkedNodeGate 634 (.mul 339 633) = true := by decide +kernel
theorem term634_correct (V : ℕ → ℝ) (h : NodeEquations V) : term634 realArithmetic V = V 634 := by
  rw [term634,term339_correct V h,term633_correct V h]
  exact (h 634 (.mul 339 633) gate634).symm
def term635 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term634 A v) (term307 A v)
private theorem gate635 : checkedNodeGate 635 (.mul 634 307) = true := by decide +kernel
theorem term635_correct (V : ℕ → ℝ) (h : NodeEquations V) : term635 realArithmetic V = V 635 := by
  rw [term635,term634_correct V h,term307_correct V h]
  exact (h 635 (.mul 634 307) gate635).symm
def term636 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term343 A v) (term311 A v)
private theorem gate636 : checkedNodeGate 636 (.mul 343 311) = true := by decide +kernel
theorem term636_correct (V : ℕ → ℝ) (h : NodeEquations V) : term636 realArithmetic V = V 636 := by
  rw [term636,term343_correct V h,term311_correct V h]
  exact (h 636 (.mul 343 311) gate636).symm
def term637 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term635 A v) (term636 A v)
private theorem gate637 : checkedNodeGate 637 (.add 635 636) = true := by decide +kernel
theorem term637_correct (V : ℕ → ℝ) (h : NodeEquations V) : term637 realArithmetic V = V 637 := by
  rw [term637,term635_correct V h,term636_correct V h]
  exact (h 637 (.add 635 636) gate637).symm
def term638 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term637 A v) (term126 A v)
private theorem gate638 : checkedNodeGate 638 (.mul 637 126) = true := by decide +kernel
theorem term638_correct (V : ℕ → ℝ) (h : NodeEquations V) : term638 realArithmetic V = V 638 := by
  rw [term638,term637_correct V h,term126_correct V h]
  exact (h 638 (.mul 637 126) gate638).symm
def term639 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term638 A v) (term605 A v)
private theorem gate639 : checkedNodeGate 639 (.mul 638 605) = true := by decide +kernel
theorem term639_correct (V : ℕ → ℝ) (h : NodeEquations V) : term639 realArithmetic V = V 639 := by
  rw [term639,term638_correct V h,term605_correct V h]
  exact (h 639 (.mul 638 605) gate639).symm
def term640 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term632 A v) (term639 A v)
private theorem gate640 : checkedNodeGate 640 (.add 632 639) = true := by decide +kernel
theorem term640_correct (V : ℕ → ℝ) (h : NodeEquations V) : term640 realArithmetic V = V 640 := by
  rw [term640,term632_correct V h,term639_correct V h]
  exact (h 640 (.add 632 639) gate640).symm
def term641 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 720
private theorem gate641 : checkedNodeGate 641 (.constant (720:ℚ)) = true := by decide +kernel
theorem term641_correct (V : ℕ → ℝ) (h : NodeEquations V) : term641 realArithmetic V = V 641 := by
  rw [term641]
  have hh := h 641 (.constant (720:ℚ)) gate641
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term642 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term339 A v) (term641 A v)
private theorem gate642 : checkedNodeGate 642 (.mul 339 641) = true := by decide +kernel
theorem term642_correct (V : ℕ → ℝ) (h : NodeEquations V) : term642 realArithmetic V = V 642 := by
  rw [term642,term339_correct V h,term641_correct V h]
  exact (h 642 (.mul 339 641) gate642).symm
def term643 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term642 A v) (term323 A v)
private theorem gate643 : checkedNodeGate 643 (.mul 642 323) = true := by decide +kernel
theorem term643_correct (V : ℕ → ℝ) (h : NodeEquations V) : term643 realArithmetic V = V 643 := by
  rw [term643,term642_correct V h,term323_correct V h]
  exact (h 643 (.mul 642 323) gate643).symm
def term644 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term343 A v) (term327 A v)
private theorem gate644 : checkedNodeGate 644 (.mul 343 327) = true := by decide +kernel
theorem term644_correct (V : ℕ → ℝ) (h : NodeEquations V) : term644 realArithmetic V = V 644 := by
  rw [term644,term343_correct V h,term327_correct V h]
  exact (h 644 (.mul 343 327) gate644).symm
end Smale7.C07
