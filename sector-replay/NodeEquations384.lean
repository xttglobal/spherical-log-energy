/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations320
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term453 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term452 A v)
private theorem gate453 : checkedNodeGate 453 (.mul 276 452) = true := by decide +kernel
theorem term453_correct (V : ℕ → ℝ) (h : NodeEquations V) : term453 realArithmetic V = V 453 := by
  rw [term453,term276_correct V h,term452_correct V h]
  exact (h 453 (.mul 276 452) gate453).symm
def term454 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term453 A v) (term447 A v)
private theorem gate454 : checkedNodeGate 454 (.mul 453 447) = true := by decide +kernel
theorem term454_correct (V : ℕ → ℝ) (h : NodeEquations V) : term454 realArithmetic V = V 454 := by
  rw [term454,term453_correct V h,term447_correct V h]
  exact (h 454 (.mul 453 447) gate454).symm
def term455 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term454 A v) (v 68)
private theorem gate455 : checkedNodeGate 455 (.mul 454 68) = true := by decide +kernel
theorem term455_correct (V : ℕ → ℝ) (h : NodeEquations V) : term455 realArithmetic V = V 455 := by
  rw [term455,term454_correct V h]
  exact (h 455 (.mul 454 68) gate455).symm
def term456 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term440 A v) (term451 A v)
private theorem gate456 : checkedNodeGate 456 (.add 440 451) = true := by decide +kernel
theorem term456_correct (V : ℕ → ℝ) (h : NodeEquations V) : term456 realArithmetic V = V 456 := by
  rw [term456,term440_correct V h,term451_correct V h]
  exact (h 456 (.add 440 451) gate456).symm
def term457 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term452 A v)
private theorem gate457 : checkedNodeGate 457 (.mul 451 452) = true := by decide +kernel
theorem term457_correct (V : ℕ → ℝ) (h : NodeEquations V) : term457 realArithmetic V = V 457 := by
  rw [term457,term451_correct V h,term452_correct V h]
  exact (h 457 (.mul 451 452) gate457).symm
def term458 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term442 A v) (term457 A v)
private theorem gate458 : checkedNodeGate 458 (.add 442 457) = true := by decide +kernel
theorem term458_correct (V : ℕ → ℝ) (h : NodeEquations V) : term458 realArithmetic V = V 458 := by
  rw [term458,term442_correct V h,term457_correct V h]
  exact (h 458 (.add 442 457) gate458).symm
def term459 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term447 A v) (term452 A v)
private theorem gate459 : checkedNodeGate 459 (.mul 447 452) = true := by decide +kernel
theorem term459_correct (V : ℕ → ℝ) (h : NodeEquations V) : term459 realArithmetic V = V 459 := by
  rw [term459,term447_correct V h,term452_correct V h]
  exact (h 459 (.mul 447 452) gate459).symm
def term460 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term459 A v) (v 68)
private theorem gate460 : checkedNodeGate 460 (.mul 459 68) = true := by decide +kernel
theorem term460_correct (V : ℕ → ℝ) (h : NodeEquations V) : term460 realArithmetic V = V 460 := by
  rw [term460,term459_correct V h]
  exact (h 460 (.mul 459 68) gate460).symm
def term461 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term445 A v) (term460 A v)
private theorem gate461 : checkedNodeGate 461 (.add 445 460) = true := by decide +kernel
theorem term461_correct (V : ℕ → ℝ) (h : NodeEquations V) : term461 realArithmetic V = V 461 := by
  rw [term461,term445_correct V h,term460_correct V h]
  exact (h 461 (.add 445 460) gate461).symm
def term462 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term260 A v)
private theorem gate462 : checkedNodeGate 462 (.neg 260) = true := by decide +kernel
theorem term462_correct (V : ℕ → ℝ) (h : NodeEquations V) : term462 realArithmetic V = V 462 := by
  rw [term462,term260_correct V h]
  exact (h 462 (.neg 260) gate462).symm
def term463 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term246 A v) (term462 A v)
private theorem gate463 : checkedNodeGate 463 (.add 246 462) = true := by decide +kernel
theorem term463_correct (V : ℕ → ℝ) (h : NodeEquations V) : term463 realArithmetic V = V 463 := by
  rw [term463,term246_correct V h,term462_correct V h]
  exact (h 463 (.add 246 462) gate463).symm
def term464 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (v 5)
private theorem gate464 : checkedNodeGate 464 (.neg 5) = true := by decide +kernel
theorem term464_correct (V : ℕ → ℝ) (h : NodeEquations V) : term464 realArithmetic V = V 464 := by
  rw [term464]
  exact (h 464 (.neg 5) gate464).symm
def term465 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term463 A v) (term464 A v)
private theorem gate465 : checkedNodeGate 465 (.add 463 464) = true := by decide +kernel
theorem term465_correct (V : ℕ → ℝ) (h : NodeEquations V) : term465 realArithmetic V = V 465 := by
  rw [term465,term463_correct V h,term464_correct V h]
  exact (h 465 (.add 463 464) gate465).symm
def term466 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term456 A v)
private theorem gate466 : checkedNodeGate 466 (.neg 456) = true := by decide +kernel
theorem term466_correct (V : ℕ → ℝ) (h : NodeEquations V) : term466 realArithmetic V = V 466 := by
  rw [term466,term456_correct V h]
  exact (h 466 (.neg 456) gate466).symm
def term467 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term465 A v) (term466 A v)
private theorem gate467 : checkedNodeGate 467 (.add 465 466) = true := by decide +kernel
theorem term467_correct (V : ℕ → ℝ) (h : NodeEquations V) : term467 realArithmetic V = V 467 := by
  rw [term467,term465_correct V h,term466_correct V h]
  exact (h 467 (.add 465 466) gate467).symm
def term468 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term124 A v) (term126 A v)
private theorem gate468 : checkedNodeGate 468 (.mul 124 126) = true := by decide +kernel
theorem term468_correct (V : ℕ → ℝ) (h : NodeEquations V) : term468 realArithmetic V = V 468 := by
  rw [term468,term124_correct V h,term126_correct V h]
  exact (h 468 (.mul 124 126) gate468).symm
def term469 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term468 A v) (term256 A v)
private theorem gate469 : checkedNodeGate 469 (.mul 468 256) = true := by decide +kernel
theorem term469_correct (V : ℕ → ℝ) (h : NodeEquations V) : term469 realArithmetic V = V 469 := by
  rw [term469,term468_correct V h,term256_correct V h]
  exact (h 469 (.mul 468 256) gate469).symm
def term470 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term469 A v) (term95 A v)
private theorem gate470 : checkedNodeGate 470 (.add 469 95) = true := by decide +kernel
theorem term470_correct (V : ℕ → ℝ) (h : NodeEquations V) : term470 realArithmetic V = V 470 := by
  rw [term470,term469_correct V h,term95_correct V h]
  exact (h 470 (.add 469 95) gate470).symm
def term471 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term258 A v)
private theorem gate471 : checkedNodeGate 471 (.neg 258) = true := by decide +kernel
theorem term471_correct (V : ℕ → ℝ) (h : NodeEquations V) : term471 realArithmetic V = V 471 := by
  rw [term471,term258_correct V h]
  exact (h 471 (.neg 258) gate471).symm
def term472 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term470 A v) (term471 A v)
private theorem gate472 : checkedNodeGate 472 (.add 470 471) = true := by decide +kernel
theorem term472_correct (V : ℕ → ℝ) (h : NodeEquations V) : term472 realArithmetic V = V 472 := by
  rw [term472,term470_correct V h,term471_correct V h]
  exact (h 472 (.add 470 471) gate472).symm
def term473 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term458 A v)
private theorem gate473 : checkedNodeGate 473 (.neg 458) = true := by decide +kernel
theorem term473_correct (V : ℕ → ℝ) (h : NodeEquations V) : term473 realArithmetic V = V 473 := by
  rw [term473,term458_correct V h]
  exact (h 473 (.neg 458) gate473).symm
def term474 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term472 A v) (term473 A v)
private theorem gate474 : checkedNodeGate 474 (.add 472 473) = true := by decide +kernel
theorem term474_correct (V : ℕ → ℝ) (h : NodeEquations V) : term474 realArithmetic V = V 474 := by
  rw [term474,term472_correct V h,term473_correct V h]
  exact (h 474 (.add 472 473) gate474).symm
def term475 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term467 A v) (term126 A v)
private theorem gate475 : checkedNodeGate 475 (.mul 467 126) = true := by decide +kernel
theorem term475_correct (V : ℕ → ℝ) (h : NodeEquations V) : term475 realArithmetic V = V 475 := by
  rw [term475,term467_correct V h,term126_correct V h]
  exact (h 475 (.mul 467 126) gate475).symm
def term476 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term475 A v)
private theorem gate476 : checkedNodeGate 476 (.neg 475) = true := by decide +kernel
theorem term476_correct (V : ℕ → ℝ) (h : NodeEquations V) : term476 realArithmetic V = V 476 := by
  rw [term476,term475_correct V h]
  exact (h 476 (.neg 475) gate476).symm
def term477 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term474 A v) (term476 A v)
private theorem gate477 : checkedNodeGate 477 (.add 474 476) = true := by decide +kernel
theorem term477_correct (V : ℕ → ℝ) (h : NodeEquations V) : term477 realArithmetic V = V 477 := by
  rw [term477,term474_correct V h,term476_correct V h]
  exact (h 477 (.add 474 476) gate477).symm
def term478 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term477 A v) (term121 A v)
private theorem gate478 : checkedNodeGate 478 (.mul 477 121) = true := by decide +kernel
theorem term478_correct (V : ℕ → ℝ) (h : NodeEquations V) : term478 realArithmetic V = V 478 := by
  rw [term478,term477_correct V h,term121_correct V h]
  exact (h 478 (.mul 477 121) gate478).symm
def term479 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term263 A v) (term461 A v)
private theorem gate479 : checkedNodeGate 479 (.mul 263 461) = true := by decide +kernel
theorem term479_correct (V : ℕ → ℝ) (h : NodeEquations V) : term479 realArithmetic V = V 479 := by
  rw [term479,term263_correct V h,term461_correct V h]
  exact (h 479 (.mul 263 461) gate479).symm
def term480 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term478 A v) (term479 A v)
private theorem gate480 : checkedNodeGate 480 (.add 478 479) = true := by decide +kernel
theorem term480_correct (V : ℕ → ℝ) (h : NodeEquations V) : term480 realArithmetic V = V 480 := by
  rw [term480,term478_correct V h,term479_correct V h]
  exact (h 480 (.add 478 479) gate480).symm
def term481 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term467 A v) (term185 A v)
private theorem gate481 : checkedNodeGate 481 (.mul 467 185) = true := by decide +kernel
theorem term481_correct (V : ℕ → ℝ) (h : NodeEquations V) : term481 realArithmetic V = V 481 := by
  rw [term481,term467_correct V h,term185_correct V h]
  exact (h 481 (.mul 467 185) gate481).symm
def term482 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term481 A v) (term467 A v)
private theorem gate482 : checkedNodeGate 482 (.mul 481 467) = true := by decide +kernel
theorem term482_correct (V : ℕ → ℝ) (h : NodeEquations V) : term482 realArithmetic V = V 482 := by
  rw [term482,term481_correct V h,term467_correct V h]
  exact (h 482 (.mul 481 467) gate482).symm
def term483 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term480 A v) (term480 A v)
private theorem gate483 : checkedNodeGate 483 (.mul 480 480) = true := by decide +kernel
theorem term483_correct (V : ℕ → ℝ) (h : NodeEquations V) : term483 realArithmetic V = V 483 := by
  rw [term483,term480_correct V h]
  exact (h 483 (.mul 480 480) gate483).symm
def term484 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term482 A v) (term483 A v)
private theorem gate484 : checkedNodeGate 484 (.add 482 483) = true := by decide +kernel
theorem term484_correct (V : ℕ → ℝ) (h : NodeEquations V) : term484 realArithmetic V = V 484 := by
  rw [term484,term482_correct V h,term483_correct V h]
  exact (h 484 (.add 482 483) gate484).symm
def term485 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term484 A v) (term95 A v)
private theorem gate485 : checkedNodeGate 485 (.mul 484 95) = true := by decide +kernel
theorem term485_correct (V : ℕ → ℝ) (h : NodeEquations V) : term485 realArithmetic V = V 485 := by
  rw [term485,term484_correct V h,term95_correct V h]
  exact (h 485 (.mul 484 95) gate485).symm
def term486 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term185 A v)
private theorem gate486 : checkedNodeGate 486 (.inv 185) = true := by decide +kernel
theorem term486_correct (V : ℕ → ℝ) (h : NodeEquations V) : term486 realArithmetic V = V 486 := by
  rw [term486,term185_correct V h]
  exact (h 486 (.inv 185) gate486).symm
def term487 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term485 A v) (term486 A v)
private theorem gate487 : checkedNodeGate 487 (.mul 485 486) = true := by decide +kernel
theorem term487_correct (V : ℕ → ℝ) (h : NodeEquations V) : term487 realArithmetic V = V 487 := by
  rw [term487,term485_correct V h,term486_correct V h]
  exact (h 487 (.mul 485 486) gate487).symm
def term488 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term115 A v) (term487 A v)
private theorem gate488 : checkedNodeGate 488 (.add 115 487) = true := by decide +kernel
theorem term488_correct (V : ℕ → ℝ) (h : NodeEquations V) : term488 realArithmetic V = V 488 := by
  rw [term488,term115_correct V h,term487_correct V h]
  exact (h 488 (.add 115 487) gate488).symm
def term489 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term275 A v) (term154 A v)
private theorem gate489 : checkedNodeGate 489 (.mul 275 154) = true := by decide +kernel
theorem term489_correct (V : ℕ → ℝ) (h : NodeEquations V) : term489 realArithmetic V = V 489 := by
  rw [term489,term275_correct V h,term154_correct V h]
  exact (h 489 (.mul 275 154) gate489).symm
def term490 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term489 A v) (term467 A v)
private theorem gate490 : checkedNodeGate 490 (.mul 489 467) = true := by decide +kernel
theorem term490_correct (V : ℕ → ℝ) (h : NodeEquations V) : term490 realArithmetic V = V 490 := by
  rw [term490,term489_correct V h,term467_correct V h]
  exact (h 490 (.mul 489 467) gate490).symm
def term491 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term279 A v) (term480 A v)
private theorem gate491 : checkedNodeGate 491 (.mul 279 480) = true := by decide +kernel
theorem term491_correct (V : ℕ → ℝ) (h : NodeEquations V) : term491 realArithmetic V = V 491 := by
  rw [term491,term279_correct V h,term480_correct V h]
  exact (h 491 (.mul 279 480) gate491).symm
def term492 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term490 A v) (term491 A v)
private theorem gate492 : checkedNodeGate 492 (.add 490 491) = true := by decide +kernel
theorem term492_correct (V : ℕ → ℝ) (h : NodeEquations V) : term492 realArithmetic V = V 492 := by
  rw [term492,term490_correct V h,term491_correct V h]
  exact (h 492 (.add 490 491) gate492).symm
def term493 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term492 A v) (term126 A v)
private theorem gate493 : checkedNodeGate 493 (.mul 492 126) = true := by decide +kernel
theorem term493_correct (V : ℕ → ℝ) (h : NodeEquations V) : term493 realArithmetic V = V 493 := by
  rw [term493,term492_correct V h,term126_correct V h]
  exact (h 493 (.mul 492 126) gate493).symm
def term494 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term169 A v)
private theorem gate494 : checkedNodeGate 494 (.inv 169) = true := by decide +kernel
theorem term494_correct (V : ℕ → ℝ) (h : NodeEquations V) : term494 realArithmetic V = V 494 := by
  rw [term494,term169_correct V h]
  exact (h 494 (.inv 169) gate494).symm
def term495 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term493 A v) (term494 A v)
private theorem gate495 : checkedNodeGate 495 (.mul 493 494) = true := by decide +kernel
theorem term495_correct (V : ℕ → ℝ) (h : NodeEquations V) : term495 realArithmetic V = V 495 := by
  rw [term495,term493_correct V h,term494_correct V h]
  exact (h 495 (.mul 493 494) gate495).symm
def term496 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term488 A v) (term495 A v)
private theorem gate496 : checkedNodeGate 496 (.add 488 495) = true := by decide +kernel
theorem term496_correct (V : ℕ → ℝ) (h : NodeEquations V) : term496 realArithmetic V = V 496 := by
  rw [term496,term488_correct V h,term495_correct V h]
  exact (h 496 (.add 488 495) gate496).symm
def term497 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term275 A v) (term356 A v)
private theorem gate497 : checkedNodeGate 497 (.mul 275 356) = true := by decide +kernel
theorem term497_correct (V : ℕ → ℝ) (h : NodeEquations V) : term497 realArithmetic V = V 497 := by
  rw [term497,term275_correct V h,term356_correct V h]
  exact (h 497 (.mul 275 356) gate497).symm
def term498 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term497 A v) (term275 A v)
private theorem gate498 : checkedNodeGate 498 (.mul 497 275) = true := by decide +kernel
theorem term498_correct (V : ℕ → ℝ) (h : NodeEquations V) : term498 realArithmetic V = V 498 := by
  rw [term498,term497_correct V h,term275_correct V h]
  exact (h 498 (.mul 497 275) gate498).symm
def term499 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term279 A v) (term279 A v)
private theorem gate499 : checkedNodeGate 499 (.mul 279 279) = true := by decide +kernel
theorem term499_correct (V : ℕ → ℝ) (h : NodeEquations V) : term499 realArithmetic V = V 499 := by
  rw [term499,term279_correct V h]
  exact (h 499 (.mul 279 279) gate499).symm
def term500 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term498 A v) (term499 A v)
private theorem gate500 : checkedNodeGate 500 (.add 498 499) = true := by decide +kernel
theorem term500_correct (V : ℕ → ℝ) (h : NodeEquations V) : term500 realArithmetic V = V 500 := by
  rw [term500,term498_correct V h,term499_correct V h]
  exact (h 500 (.add 498 499) gate500).symm
def term501 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term500 A v) (term95 A v)
private theorem gate501 : checkedNodeGate 501 (.mul 500 95) = true := by decide +kernel
theorem term501_correct (V : ℕ → ℝ) (h : NodeEquations V) : term501 realArithmetic V = V 501 := by
  rw [term501,term500_correct V h,term95_correct V h]
  exact (h 501 (.mul 500 95) gate501).symm
def term502 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term154 A v)
private theorem gate502 : checkedNodeGate 502 (.inv 154) = true := by decide +kernel
theorem term502_correct (V : ℕ → ℝ) (h : NodeEquations V) : term502 realArithmetic V = V 502 := by
  rw [term502,term154_correct V h]
  exact (h 502 (.inv 154) gate502).symm
def term503 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term501 A v) (term502 A v)
private theorem gate503 : checkedNodeGate 503 (.mul 501 502) = true := by decide +kernel
theorem term503_correct (V : ℕ → ℝ) (h : NodeEquations V) : term503 realArithmetic V = V 503 := by
  rw [term503,term501_correct V h,term502_correct V h]
  exact (h 503 (.mul 501 502) gate503).symm
def term504 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term496 A v) (term503 A v)
private theorem gate504 : checkedNodeGate 504 (.add 496 503) = true := by decide +kernel
theorem term504_correct (V : ℕ → ℝ) (h : NodeEquations V) : term504 realArithmetic V = V 504 := by
  rw [term504,term496_correct V h,term503_correct V h]
  exact (h 504 (.add 496 503) gate504).symm
def term505 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term292 A v) (term324 A v)
private theorem gate505 : checkedNodeGate 505 (.mul 292 324) = true := by decide +kernel
theorem term505_correct (V : ℕ → ℝ) (h : NodeEquations V) : term505 realArithmetic V = V 505 := by
  rw [term505,term292_correct V h,term324_correct V h]
  exact (h 505 (.mul 292 324) gate505).symm
def term506 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term505 A v) (term467 A v)
private theorem gate506 : checkedNodeGate 506 (.mul 505 467) = true := by decide +kernel
theorem term506_correct (V : ℕ → ℝ) (h : NodeEquations V) : term506 realArithmetic V = V 506 := by
  rw [term506,term505_correct V h,term467_correct V h]
  exact (h 506 (.mul 505 467) gate506).symm
def term507 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term295 A v) (term480 A v)
private theorem gate507 : checkedNodeGate 507 (.mul 295 480) = true := by decide +kernel
theorem term507_correct (V : ℕ → ℝ) (h : NodeEquations V) : term507 realArithmetic V = V 507 := by
  rw [term507,term295_correct V h,term480_correct V h]
  exact (h 507 (.mul 295 480) gate507).symm
def term508 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term506 A v) (term507 A v)
private theorem gate508 : checkedNodeGate 508 (.add 506 507) = true := by decide +kernel
theorem term508_correct (V : ℕ → ℝ) (h : NodeEquations V) : term508 realArithmetic V = V 508 := by
  rw [term508,term506_correct V h,term507_correct V h]
  exact (h 508 (.add 506 507) gate508).symm
def term509 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term508 A v) (term126 A v)
private theorem gate509 : checkedNodeGate 509 (.mul 508 126) = true := by decide +kernel
theorem term509_correct (V : ℕ → ℝ) (h : NodeEquations V) : term509 realArithmetic V = V 509 := by
  rw [term509,term508_correct V h,term126_correct V h]
  exact (h 509 (.mul 508 126) gate509).symm
def term510 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 14
private theorem gate510 : checkedNodeGate 510 (.constant (14:ℚ)) = true := by decide +kernel
theorem term510_correct (V : ℕ → ℝ) (h : NodeEquations V) : term510 realArithmetic V = V 510 := by
  rw [term510]
  have hh := h 510 (.constant (14:ℚ)) gate510
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term511 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term510 A v)
private theorem gate511 : checkedNodeGate 511 (.inv 510) = true := by decide +kernel
theorem term511_correct (V : ℕ → ℝ) (h : NodeEquations V) : term511 realArithmetic V = V 511 := by
  rw [term511,term510_correct V h]
  exact (h 511 (.inv 510) gate511).symm
def term512 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term509 A v) (term511 A v)
private theorem gate512 : checkedNodeGate 512 (.mul 509 511) = true := by decide +kernel
theorem term512_correct (V : ℕ → ℝ) (h : NodeEquations V) : term512 realArithmetic V = V 512 := by
  rw [term512,term509_correct V h,term511_correct V h]
  exact (h 512 (.mul 509 511) gate512).symm
def term513 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term504 A v) (term512 A v)
private theorem gate513 : checkedNodeGate 513 (.add 504 512) = true := by decide +kernel
theorem term513_correct (V : ℕ → ℝ) (h : NodeEquations V) : term513 realArithmetic V = V 513 := by
  rw [term513,term504_correct V h,term512_correct V h]
  exact (h 513 (.add 504 512) gate513).symm
def term514 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term292 A v) (term452 A v)
private theorem gate514 : checkedNodeGate 514 (.mul 292 452) = true := by decide +kernel
theorem term514_correct (V : ℕ → ℝ) (h : NodeEquations V) : term514 realArithmetic V = V 514 := by
  rw [term514,term292_correct V h,term452_correct V h]
  exact (h 514 (.mul 292 452) gate514).symm
def term515 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term514 A v) (term275 A v)
private theorem gate515 : checkedNodeGate 515 (.mul 514 275) = true := by decide +kernel
theorem term515_correct (V : ℕ → ℝ) (h : NodeEquations V) : term515 realArithmetic V = V 515 := by
  rw [term515,term514_correct V h,term275_correct V h]
  exact (h 515 (.mul 514 275) gate515).symm
def term516 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term295 A v) (term279 A v)
private theorem gate516 : checkedNodeGate 516 (.mul 295 279) = true := by decide +kernel
theorem term516_correct (V : ℕ → ℝ) (h : NodeEquations V) : term516 realArithmetic V = V 516 := by
  rw [term516,term295_correct V h,term279_correct V h]
  exact (h 516 (.mul 295 279) gate516).symm
end Smale7.C07
