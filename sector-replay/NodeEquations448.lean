/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations384
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term517 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term515 A v) (term516 A v)
private theorem gate517 : checkedNodeGate 517 (.add 515 516) = true := by decide +kernel
theorem term517_correct (V : ℕ → ℝ) (h : NodeEquations V) : term517 realArithmetic V = V 517 := by
  rw [term517,term515_correct V h,term516_correct V h]
  exact (h 517 (.add 515 516) gate517).symm
def term518 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term517 A v) (term126 A v)
private theorem gate518 : checkedNodeGate 518 (.mul 517 126) = true := by decide +kernel
theorem term518_correct (V : ℕ → ℝ) (h : NodeEquations V) : term518 realArithmetic V = V 518 := by
  rw [term518,term517_correct V h,term126_correct V h]
  exact (h 518 (.mul 517 126) gate518).symm
def term519 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term308 A v)
private theorem gate519 : checkedNodeGate 519 (.inv 308) = true := by decide +kernel
theorem term519_correct (V : ℕ → ℝ) (h : NodeEquations V) : term519 realArithmetic V = V 519 := by
  rw [term519,term308_correct V h]
  exact (h 519 (.inv 308) gate519).symm
def term520 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term518 A v) (term519 A v)
private theorem gate520 : checkedNodeGate 520 (.mul 518 519) = true := by decide +kernel
theorem term520_correct (V : ℕ → ℝ) (h : NodeEquations V) : term520 realArithmetic V = V 520 := by
  rw [term520,term518_correct V h,term519_correct V h]
  exact (h 520 (.mul 518 519) gate520).symm
def term521 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term513 A v) (term520 A v)
private theorem gate521 : checkedNodeGate 521 (.add 513 520) = true := by decide +kernel
theorem term521_correct (V : ℕ → ℝ) (h : NodeEquations V) : term521 realArithmetic V = V 521 := by
  rw [term521,term513_correct V h,term520_correct V h]
  exact (h 521 (.add 513 520) gate521).symm
def term522 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 144
private theorem gate522 : checkedNodeGate 522 (.constant (144:ℚ)) = true := by decide +kernel
theorem term522_correct (V : ℕ → ℝ) (h : NodeEquations V) : term522 realArithmetic V = V 522 := by
  rw [term522]
  have hh := h 522 (.constant (144:ℚ)) gate522
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term523 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term292 A v) (term522 A v)
private theorem gate523 : checkedNodeGate 523 (.mul 292 522) = true := by decide +kernel
theorem term523_correct (V : ℕ → ℝ) (h : NodeEquations V) : term523 realArithmetic V = V 523 := by
  rw [term523,term292_correct V h,term522_correct V h]
  exact (h 523 (.mul 292 522) gate523).symm
def term524 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term523 A v) (term292 A v)
private theorem gate524 : checkedNodeGate 524 (.mul 523 292) = true := by decide +kernel
theorem term524_correct (V : ℕ → ℝ) (h : NodeEquations V) : term524 realArithmetic V = V 524 := by
  rw [term524,term523_correct V h,term292_correct V h]
  exact (h 524 (.mul 523 292) gate524).symm
def term525 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term295 A v) (term295 A v)
private theorem gate525 : checkedNodeGate 525 (.mul 295 295) = true := by decide +kernel
theorem term525_correct (V : ℕ → ℝ) (h : NodeEquations V) : term525 realArithmetic V = V 525 := by
  rw [term525,term295_correct V h]
  exact (h 525 (.mul 295 295) gate525).symm
def term526 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term524 A v) (term525 A v)
private theorem gate526 : checkedNodeGate 526 (.add 524 525) = true := by decide +kernel
theorem term526_correct (V : ℕ → ℝ) (h : NodeEquations V) : term526 realArithmetic V = V 526 := by
  rw [term526,term524_correct V h,term525_correct V h]
  exact (h 526 (.add 524 525) gate526).symm
def term527 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term526 A v) (term95 A v)
private theorem gate527 : checkedNodeGate 527 (.mul 526 95) = true := by decide +kernel
theorem term527_correct (V : ℕ → ℝ) (h : NodeEquations V) : term527 realArithmetic V = V 527 := by
  rw [term527,term526_correct V h,term95_correct V h]
  exact (h 527 (.mul 526 95) gate527).symm
def term528 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term324 A v)
private theorem gate528 : checkedNodeGate 528 (.inv 324) = true := by decide +kernel
theorem term528_correct (V : ℕ → ℝ) (h : NodeEquations V) : term528 realArithmetic V = V 528 := by
  rw [term528,term324_correct V h]
  exact (h 528 (.inv 324) gate528).symm
def term529 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term527 A v) (term528 A v)
private theorem gate529 : checkedNodeGate 529 (.mul 527 528) = true := by decide +kernel
theorem term529_correct (V : ℕ → ℝ) (h : NodeEquations V) : term529 realArithmetic V = V 529 := by
  rw [term529,term527_correct V h,term528_correct V h]
  exact (h 529 (.mul 527 528) gate529).symm
def term530 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term521 A v) (term529 A v)
private theorem gate530 : checkedNodeGate 530 (.add 521 529) = true := by decide +kernel
theorem term530_correct (V : ℕ → ℝ) (h : NodeEquations V) : term530 realArithmetic V = V 530 := by
  rw [term530,term521_correct V h,term529_correct V h]
  exact (h 530 (.add 521 529) gate530).symm
def term531 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term307 A v) (term356 A v)
private theorem gate531 : checkedNodeGate 531 (.mul 307 356) = true := by decide +kernel
theorem term531_correct (V : ℕ → ℝ) (h : NodeEquations V) : term531 realArithmetic V = V 531 := by
  rw [term531,term307_correct V h,term356_correct V h]
  exact (h 531 (.mul 307 356) gate531).symm
def term532 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term531 A v) (term467 A v)
private theorem gate532 : checkedNodeGate 532 (.mul 531 467) = true := by decide +kernel
theorem term532_correct (V : ℕ → ℝ) (h : NodeEquations V) : term532 realArithmetic V = V 532 := by
  rw [term532,term531_correct V h,term467_correct V h]
  exact (h 532 (.mul 531 467) gate532).symm
def term533 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term311 A v) (term480 A v)
private theorem gate533 : checkedNodeGate 533 (.mul 311 480) = true := by decide +kernel
theorem term533_correct (V : ℕ → ℝ) (h : NodeEquations V) : term533 realArithmetic V = V 533 := by
  rw [term533,term311_correct V h,term480_correct V h]
  exact (h 533 (.mul 311 480) gate533).symm
def term534 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term532 A v) (term533 A v)
private theorem gate534 : checkedNodeGate 534 (.add 532 533) = true := by decide +kernel
theorem term534_correct (V : ℕ → ℝ) (h : NodeEquations V) : term534 realArithmetic V = V 534 := by
  rw [term534,term532_correct V h,term533_correct V h]
  exact (h 534 (.add 532 533) gate534).symm
def term535 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term534 A v) (term126 A v)
private theorem gate535 : checkedNodeGate 535 (.mul 534 126) = true := by decide +kernel
theorem term535_correct (V : ℕ → ℝ) (h : NodeEquations V) : term535 realArithmetic V = V 535 := by
  rw [term535,term534_correct V h,term126_correct V h]
  exact (h 535 (.mul 534 126) gate535).symm
def term536 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 20
private theorem gate536 : checkedNodeGate 536 (.constant (20:ℚ)) = true := by decide +kernel
theorem term536_correct (V : ℕ → ℝ) (h : NodeEquations V) : term536 realArithmetic V = V 536 := by
  rw [term536]
  have hh := h 536 (.constant (20:ℚ)) gate536
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term537 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term536 A v)
private theorem gate537 : checkedNodeGate 537 (.inv 536) = true := by decide +kernel
theorem term537_correct (V : ℕ → ℝ) (h : NodeEquations V) : term537 realArithmetic V = V 537 := by
  rw [term537,term536_correct V h]
  exact (h 537 (.inv 536) gate537).symm
def term538 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term535 A v) (term537 A v)
private theorem gate538 : checkedNodeGate 538 (.mul 535 537) = true := by decide +kernel
theorem term538_correct (V : ℕ → ℝ) (h : NodeEquations V) : term538 realArithmetic V = V 538 := by
  rw [term538,term535_correct V h,term537_correct V h]
  exact (h 538 (.mul 535 537) gate538).symm
def term539 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term530 A v) (term538 A v)
private theorem gate539 : checkedNodeGate 539 (.add 530 538) = true := by decide +kernel
theorem term539_correct (V : ℕ → ℝ) (h : NodeEquations V) : term539 realArithmetic V = V 539 := by
  rw [term539,term530_correct V h,term538_correct V h]
  exact (h 539 (.add 530 538) gate539).symm
def term540 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 108
private theorem gate540 : checkedNodeGate 540 (.constant (108:ℚ)) = true := by decide +kernel
theorem term540_correct (V : ℕ → ℝ) (h : NodeEquations V) : term540 realArithmetic V = V 540 := by
  rw [term540]
  have hh := h 540 (.constant (108:ℚ)) gate540
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term541 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term307 A v) (term540 A v)
private theorem gate541 : checkedNodeGate 541 (.mul 307 540) = true := by decide +kernel
theorem term541_correct (V : ℕ → ℝ) (h : NodeEquations V) : term541 realArithmetic V = V 541 := by
  rw [term541,term307_correct V h,term540_correct V h]
  exact (h 541 (.mul 307 540) gate541).symm
def term542 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term541 A v) (term275 A v)
private theorem gate542 : checkedNodeGate 542 (.mul 541 275) = true := by decide +kernel
theorem term542_correct (V : ℕ → ℝ) (h : NodeEquations V) : term542 realArithmetic V = V 542 := by
  rw [term542,term541_correct V h,term275_correct V h]
  exact (h 542 (.mul 541 275) gate542).symm
def term543 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term311 A v) (term279 A v)
private theorem gate543 : checkedNodeGate 543 (.mul 311 279) = true := by decide +kernel
theorem term543_correct (V : ℕ → ℝ) (h : NodeEquations V) : term543 realArithmetic V = V 543 := by
  rw [term543,term311_correct V h,term279_correct V h]
  exact (h 543 (.mul 311 279) gate543).symm
def term544 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term542 A v) (term543 A v)
private theorem gate544 : checkedNodeGate 544 (.add 542 543) = true := by decide +kernel
theorem term544_correct (V : ℕ → ℝ) (h : NodeEquations V) : term544 realArithmetic V = V 544 := by
  rw [term544,term542_correct V h,term543_correct V h]
  exact (h 544 (.add 542 543) gate544).symm
def term545 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term544 A v) (term126 A v)
private theorem gate545 : checkedNodeGate 545 (.mul 544 126) = true := by decide +kernel
theorem term545_correct (V : ℕ → ℝ) (h : NodeEquations V) : term545 realArithmetic V = V 545 := by
  rw [term545,term544_correct V h,term126_correct V h]
  exact (h 545 (.mul 544 126) gate545).symm
def term546 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term545 A v) (term528 A v)
private theorem gate546 : checkedNodeGate 546 (.mul 545 528) = true := by decide +kernel
theorem term546_correct (V : ℕ → ℝ) (h : NodeEquations V) : term546 realArithmetic V = V 546 := by
  rw [term546,term545_correct V h,term528_correct V h]
  exact (h 546 (.mul 545 528) gate546).symm
def term547 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term539 A v) (term546 A v)
private theorem gate547 : checkedNodeGate 547 (.add 539 546) = true := by decide +kernel
theorem term547_correct (V : ℕ → ℝ) (h : NodeEquations V) : term547 realArithmetic V = V 547 := by
  rw [term547,term539_correct V h,term546_correct V h]
  exact (h 547 (.add 539 546) gate547).symm
def term548 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 216
private theorem gate548 : checkedNodeGate 548 (.constant (216:ℚ)) = true := by decide +kernel
theorem term548_correct (V : ℕ → ℝ) (h : NodeEquations V) : term548 realArithmetic V = V 548 := by
  rw [term548]
  have hh := h 548 (.constant (216:ℚ)) gate548
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term549 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term307 A v) (term548 A v)
private theorem gate549 : checkedNodeGate 549 (.mul 307 548) = true := by decide +kernel
theorem term549_correct (V : ℕ → ℝ) (h : NodeEquations V) : term549 realArithmetic V = V 549 := by
  rw [term549,term307_correct V h,term548_correct V h]
  exact (h 549 (.mul 307 548) gate549).symm
def term550 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term549 A v) (term292 A v)
private theorem gate550 : checkedNodeGate 550 (.mul 549 292) = true := by decide +kernel
theorem term550_correct (V : ℕ → ℝ) (h : NodeEquations V) : term550 realArithmetic V = V 550 := by
  rw [term550,term549_correct V h,term292_correct V h]
  exact (h 550 (.mul 549 292) gate550).symm
def term551 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term311 A v) (term295 A v)
private theorem gate551 : checkedNodeGate 551 (.mul 311 295) = true := by decide +kernel
theorem term551_correct (V : ℕ → ℝ) (h : NodeEquations V) : term551 realArithmetic V = V 551 := by
  rw [term551,term311_correct V h,term295_correct V h]
  exact (h 551 (.mul 311 295) gate551).symm
def term552 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term550 A v) (term551 A v)
private theorem gate552 : checkedNodeGate 552 (.add 550 551) = true := by decide +kernel
theorem term552_correct (V : ℕ → ℝ) (h : NodeEquations V) : term552 realArithmetic V = V 552 := by
  rw [term552,term550_correct V h,term551_correct V h]
  exact (h 552 (.add 550 551) gate552).symm
def term553 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term552 A v) (term126 A v)
private theorem gate553 : checkedNodeGate 553 (.mul 552 126) = true := by decide +kernel
theorem term553_correct (V : ℕ → ℝ) (h : NodeEquations V) : term553 realArithmetic V = V 553 := by
  rw [term553,term552_correct V h,term126_correct V h]
  exact (h 553 (.mul 552 126) gate553).symm
def term554 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term340 A v)
private theorem gate554 : checkedNodeGate 554 (.inv 340) = true := by decide +kernel
theorem term554_correct (V : ℕ → ℝ) (h : NodeEquations V) : term554 realArithmetic V = V 554 := by
  rw [term554,term340_correct V h]
  exact (h 554 (.inv 340) gate554).symm
def term555 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term553 A v) (term554 A v)
private theorem gate555 : checkedNodeGate 555 (.mul 553 554) = true := by decide +kernel
theorem term555_correct (V : ℕ → ℝ) (h : NodeEquations V) : term555 realArithmetic V = V 555 := by
  rw [term555,term553_correct V h,term554_correct V h]
  exact (h 555 (.mul 553 554) gate555).symm
def term556 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term547 A v) (term555 A v)
private theorem gate556 : checkedNodeGate 556 (.add 547 555) = true := by decide +kernel
theorem term556_correct (V : ℕ → ℝ) (h : NodeEquations V) : term556 realArithmetic V = V 556 := by
  rw [term556,term547_correct V h,term555_correct V h]
  exact (h 556 (.add 547 555) gate556).symm
def term557 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 324
private theorem gate557 : checkedNodeGate 557 (.constant (324:ℚ)) = true := by decide +kernel
theorem term557_correct (V : ℕ → ℝ) (h : NodeEquations V) : term557 realArithmetic V = V 557 := by
  rw [term557]
  have hh := h 557 (.constant (324:ℚ)) gate557
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term558 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term307 A v) (term557 A v)
private theorem gate558 : checkedNodeGate 558 (.mul 307 557) = true := by decide +kernel
theorem term558_correct (V : ℕ → ℝ) (h : NodeEquations V) : term558 realArithmetic V = V 558 := by
  rw [term558,term307_correct V h,term557_correct V h]
  exact (h 558 (.mul 307 557) gate558).symm
def term559 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term558 A v) (term307 A v)
private theorem gate559 : checkedNodeGate 559 (.mul 558 307) = true := by decide +kernel
theorem term559_correct (V : ℕ → ℝ) (h : NodeEquations V) : term559 realArithmetic V = V 559 := by
  rw [term559,term558_correct V h,term307_correct V h]
  exact (h 559 (.mul 558 307) gate559).symm
def term560 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term311 A v) (term311 A v)
private theorem gate560 : checkedNodeGate 560 (.mul 311 311) = true := by decide +kernel
theorem term560_correct (V : ℕ → ℝ) (h : NodeEquations V) : term560 realArithmetic V = V 560 := by
  rw [term560,term311_correct V h]
  exact (h 560 (.mul 311 311) gate560).symm
def term561 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term559 A v) (term560 A v)
private theorem gate561 : checkedNodeGate 561 (.add 559 560) = true := by decide +kernel
theorem term561_correct (V : ℕ → ℝ) (h : NodeEquations V) : term561 realArithmetic V = V 561 := by
  rw [term561,term559_correct V h,term560_correct V h]
  exact (h 561 (.add 559 560) gate561).symm
def term562 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term561 A v) (term95 A v)
private theorem gate562 : checkedNodeGate 562 (.mul 561 95) = true := by decide +kernel
theorem term562_correct (V : ℕ → ℝ) (h : NodeEquations V) : term562 realArithmetic V = V 562 := by
  rw [term562,term561_correct V h,term95_correct V h]
  exact (h 562 (.mul 561 95) gate562).symm
def term563 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term356 A v)
private theorem gate563 : checkedNodeGate 563 (.inv 356) = true := by decide +kernel
theorem term563_correct (V : ℕ → ℝ) (h : NodeEquations V) : term563 realArithmetic V = V 563 := by
  rw [term563,term356_correct V h]
  exact (h 563 (.inv 356) gate563).symm
def term564 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term562 A v) (term563 A v)
private theorem gate564 : checkedNodeGate 564 (.mul 562 563) = true := by decide +kernel
theorem term564_correct (V : ℕ → ℝ) (h : NodeEquations V) : term564 realArithmetic V = V 564 := by
  rw [term564,term562_correct V h,term563_correct V h]
  exact (h 564 (.mul 562 563) gate564).symm
def term565 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term556 A v) (term564 A v)
private theorem gate565 : checkedNodeGate 565 (.add 556 564) = true := by decide +kernel
theorem term565_correct (V : ℕ → ℝ) (h : NodeEquations V) : term565 realArithmetic V = V 565 := by
  rw [term565,term556_correct V h,term564_correct V h]
  exact (h 565 (.add 556 564) gate565).symm
def term566 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term323 A v) (term388 A v)
private theorem gate566 : checkedNodeGate 566 (.mul 323 388) = true := by decide +kernel
theorem term566_correct (V : ℕ → ℝ) (h : NodeEquations V) : term566 realArithmetic V = V 566 := by
  rw [term566,term323_correct V h,term388_correct V h]
  exact (h 566 (.mul 323 388) gate566).symm
def term567 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term566 A v) (term467 A v)
private theorem gate567 : checkedNodeGate 567 (.mul 566 467) = true := by decide +kernel
theorem term567_correct (V : ℕ → ℝ) (h : NodeEquations V) : term567 realArithmetic V = V 567 := by
  rw [term567,term566_correct V h,term467_correct V h]
  exact (h 567 (.mul 566 467) gate567).symm
def term568 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term327 A v) (term480 A v)
private theorem gate568 : checkedNodeGate 568 (.mul 327 480) = true := by decide +kernel
theorem term568_correct (V : ℕ → ℝ) (h : NodeEquations V) : term568 realArithmetic V = V 568 := by
  rw [term568,term327_correct V h,term480_correct V h]
  exact (h 568 (.mul 327 480) gate568).symm
def term569 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term567 A v) (term568 A v)
private theorem gate569 : checkedNodeGate 569 (.add 567 568) = true := by decide +kernel
theorem term569_correct (V : ℕ → ℝ) (h : NodeEquations V) : term569 realArithmetic V = V 569 := by
  rw [term569,term567_correct V h,term568_correct V h]
  exact (h 569 (.add 567 568) gate569).symm
def term570 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term569 A v) (term126 A v)
private theorem gate570 : checkedNodeGate 570 (.mul 569 126) = true := by decide +kernel
theorem term570_correct (V : ℕ → ℝ) (h : NodeEquations V) : term570 realArithmetic V = V 570 := by
  rw [term570,term569_correct V h,term126_correct V h]
  exact (h 570 (.mul 569 126) gate570).symm
def term571 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 26
private theorem gate571 : checkedNodeGate 571 (.constant (26:ℚ)) = true := by decide +kernel
theorem term571_correct (V : ℕ → ℝ) (h : NodeEquations V) : term571 realArithmetic V = V 571 := by
  rw [term571]
  have hh := h 571 (.constant (26:ℚ)) gate571
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term572 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term571 A v)
private theorem gate572 : checkedNodeGate 572 (.inv 571) = true := by decide +kernel
theorem term572_correct (V : ℕ → ℝ) (h : NodeEquations V) : term572 realArithmetic V = V 572 := by
  rw [term572,term571_correct V h]
  exact (h 572 (.inv 571) gate572).symm
def term573 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term570 A v) (term572 A v)
private theorem gate573 : checkedNodeGate 573 (.mul 570 572) = true := by decide +kernel
theorem term573_correct (V : ℕ → ℝ) (h : NodeEquations V) : term573 realArithmetic V = V 573 := by
  rw [term573,term570_correct V h,term572_correct V h]
  exact (h 573 (.mul 570 572) gate573).symm
def term574 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term565 A v) (term573 A v)
private theorem gate574 : checkedNodeGate 574 (.add 565 573) = true := by decide +kernel
theorem term574_correct (V : ℕ → ℝ) (h : NodeEquations V) : term574 realArithmetic V = V 574 := by
  rw [term574,term565_correct V h,term573_correct V h]
  exact (h 574 (.add 565 573) gate574).symm
def term575 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term323 A v) (term522 A v)
private theorem gate575 : checkedNodeGate 575 (.mul 323 522) = true := by decide +kernel
theorem term575_correct (V : ℕ → ℝ) (h : NodeEquations V) : term575 realArithmetic V = V 575 := by
  rw [term575,term323_correct V h,term522_correct V h]
  exact (h 575 (.mul 323 522) gate575).symm
def term576 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term575 A v) (term275 A v)
private theorem gate576 : checkedNodeGate 576 (.mul 575 275) = true := by decide +kernel
theorem term576_correct (V : ℕ → ℝ) (h : NodeEquations V) : term576 realArithmetic V = V 576 := by
  rw [term576,term575_correct V h,term275_correct V h]
  exact (h 576 (.mul 575 275) gate576).symm
def term577 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term327 A v) (term279 A v)
private theorem gate577 : checkedNodeGate 577 (.mul 327 279) = true := by decide +kernel
theorem term577_correct (V : ℕ → ℝ) (h : NodeEquations V) : term577 realArithmetic V = V 577 := by
  rw [term577,term327_correct V h,term279_correct V h]
  exact (h 577 (.mul 327 279) gate577).symm
def term578 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term576 A v) (term577 A v)
private theorem gate578 : checkedNodeGate 578 (.add 576 577) = true := by decide +kernel
theorem term578_correct (V : ℕ → ℝ) (h : NodeEquations V) : term578 realArithmetic V = V 578 := by
  rw [term578,term576_correct V h,term577_correct V h]
  exact (h 578 (.add 576 577) gate578).symm
def term579 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term578 A v) (term126 A v)
private theorem gate579 : checkedNodeGate 579 (.mul 578 126) = true := by decide +kernel
theorem term579_correct (V : ℕ → ℝ) (h : NodeEquations V) : term579 realArithmetic V = V 579 := by
  rw [term579,term578_correct V h,term126_correct V h]
  exact (h 579 (.mul 578 126) gate579).symm
def term580 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term579 A v) (term554 A v)
private theorem gate580 : checkedNodeGate 580 (.mul 579 554) = true := by decide +kernel
theorem term580_correct (V : ℕ → ℝ) (h : NodeEquations V) : term580 realArithmetic V = V 580 := by
  rw [term580,term579_correct V h,term554_correct V h]
  exact (h 580 (.mul 579 554) gate580).symm
end Smale7.C07
