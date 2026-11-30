/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations256
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term389 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term388 A v)
private theorem gate389 : checkedNodeGate 389 (.mul 276 388) = true := by decide +kernel
theorem term389_correct (V : ℕ → ℝ) (h : NodeEquations V) : term389 realArithmetic V = V 389 := by
  rw [term389,term276_correct V h,term388_correct V h]
  exact (h 389 (.mul 276 388) gate389).symm
def term390 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term389 A v) (term383 A v)
private theorem gate390 : checkedNodeGate 390 (.mul 389 383) = true := by decide +kernel
theorem term390_correct (V : ℕ → ℝ) (h : NodeEquations V) : term390 realArithmetic V = V 390 := by
  rw [term390,term389_correct V h,term383_correct V h]
  exact (h 390 (.mul 389 383) gate390).symm
def term391 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term390 A v) (v 64)
private theorem gate391 : checkedNodeGate 391 (.mul 390 64) = true := by decide +kernel
theorem term391_correct (V : ℕ → ℝ) (h : NodeEquations V) : term391 realArithmetic V = V 391 := by
  rw [term391,term390_correct V h]
  exact (h 391 (.mul 390 64) gate391).symm
def term392 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term376 A v) (term387 A v)
private theorem gate392 : checkedNodeGate 392 (.add 376 387) = true := by decide +kernel
theorem term392_correct (V : ℕ → ℝ) (h : NodeEquations V) : term392 realArithmetic V = V 392 := by
  rw [term392,term376_correct V h,term387_correct V h]
  exact (h 392 (.add 376 387) gate392).symm
def term393 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term387 A v) (term388 A v)
private theorem gate393 : checkedNodeGate 393 (.mul 387 388) = true := by decide +kernel
theorem term393_correct (V : ℕ → ℝ) (h : NodeEquations V) : term393 realArithmetic V = V 393 := by
  rw [term393,term387_correct V h,term388_correct V h]
  exact (h 393 (.mul 387 388) gate393).symm
def term394 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term378 A v) (term393 A v)
private theorem gate394 : checkedNodeGate 394 (.add 378 393) = true := by decide +kernel
theorem term394_correct (V : ℕ → ℝ) (h : NodeEquations V) : term394 realArithmetic V = V 394 := by
  rw [term394,term378_correct V h,term393_correct V h]
  exact (h 394 (.add 378 393) gate394).symm
def term395 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term383 A v) (term388 A v)
private theorem gate395 : checkedNodeGate 395 (.mul 383 388) = true := by decide +kernel
theorem term395_correct (V : ℕ → ℝ) (h : NodeEquations V) : term395 realArithmetic V = V 395 := by
  rw [term395,term383_correct V h,term388_correct V h]
  exact (h 395 (.mul 383 388) gate395).symm
def term396 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term395 A v) (v 64)
private theorem gate396 : checkedNodeGate 396 (.mul 395 64) = true := by decide +kernel
theorem term396_correct (V : ℕ → ℝ) (h : NodeEquations V) : term396 realArithmetic V = V 396 := by
  rw [term396,term395_correct V h]
  exact (h 396 (.mul 395 64) gate396).symm
def term397 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term381 A v) (term396 A v)
private theorem gate397 : checkedNodeGate 397 (.add 381 396) = true := by decide +kernel
theorem term397_correct (V : ℕ → ℝ) (h : NodeEquations V) : term397 realArithmetic V = V 397 := by
  rw [term397,term381_correct V h,term396_correct V h]
  exact (h 397 (.add 381 396) gate397).symm
def term398 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term382 A v) (term268 A v)
private theorem gate398 : checkedNodeGate 398 (.mul 382 268) = true := by decide +kernel
theorem term398_correct (V : ℕ → ℝ) (h : NodeEquations V) : term398 realArithmetic V = V 398 := by
  rw [term398,term382_correct V h,term268_correct V h]
  exact (h 398 (.mul 382 268) gate398).symm
def term399 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term398 A v) (v 39)
private theorem gate399 : checkedNodeGate 399 (.mul 398 39) = true := by decide +kernel
theorem term399_correct (V : ℕ → ℝ) (h : NodeEquations V) : term399 realArithmetic V = V 399 := by
  rw [term399,term398_correct V h]
  exact (h 399 (.mul 398 39) gate399).symm
def term400 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 53) (term271 A v)
private theorem gate400 : checkedNodeGate 400 (.add 53 271) = true := by decide +kernel
theorem term400_correct (V : ℕ → ℝ) (h : NodeEquations V) : term400 realArithmetic V = V 400 := by
  rw [term400,term271_correct V h]
  exact (h 400 (.add 53 271) gate400).symm
def term401 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term400 A v)
private theorem gate401 : checkedNodeGate 401 (.mul 265 400) = true := by decide +kernel
theorem term401_correct (V : ℕ → ℝ) (h : NodeEquations V) : term401 realArithmetic V = V 401 := by
  rw [term401,term265_correct V h,term400_correct V h]
  exact (h 401 (.mul 265 400) gate401).symm
def term402 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term401 A v) (term270 A v)
private theorem gate402 : checkedNodeGate 402 (.add 401 270) = true := by decide +kernel
theorem term402_correct (V : ℕ → ℝ) (h : NodeEquations V) : term402 realArithmetic V = V 402 := by
  rw [term402,term401_correct V h,term270_correct V h]
  exact (h 402 (.add 401 270) gate402).symm
def term403 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term399 A v) (term402 A v)
private theorem gate403 : checkedNodeGate 403 (.mul 399 402) = true := by decide +kernel
theorem term403_correct (V : ℕ → ℝ) (h : NodeEquations V) : term403 realArithmetic V = V 403 := by
  rw [term403,term399_correct V h,term402_correct V h]
  exact (h 403 (.mul 399 402) gate403).symm
def term404 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 54
private theorem gate404 : checkedNodeGate 404 (.constant (54:ℚ)) = true := by decide +kernel
theorem term404_correct (V : ℕ → ℝ) (h : NodeEquations V) : term404 realArithmetic V = V 404 := by
  rw [term404]
  have hh := h 404 (.constant (54:ℚ)) gate404
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term405 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term404 A v)
private theorem gate405 : checkedNodeGate 405 (.mul 276 404) = true := by decide +kernel
theorem term405_correct (V : ℕ → ℝ) (h : NodeEquations V) : term405 realArithmetic V = V 405 := by
  rw [term405,term276_correct V h,term404_correct V h]
  exact (h 405 (.mul 276 404) gate405).symm
def term406 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term405 A v) (term399 A v)
private theorem gate406 : checkedNodeGate 406 (.mul 405 399) = true := by decide +kernel
theorem term406_correct (V : ℕ → ℝ) (h : NodeEquations V) : term406 realArithmetic V = V 406 := by
  rw [term406,term405_correct V h,term399_correct V h]
  exact (h 406 (.mul 405 399) gate406).symm
def term407 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term406 A v) (v 65)
private theorem gate407 : checkedNodeGate 407 (.mul 406 65) = true := by decide +kernel
theorem term407_correct (V : ℕ → ℝ) (h : NodeEquations V) : term407 realArithmetic V = V 407 := by
  rw [term407,term406_correct V h]
  exact (h 407 (.mul 406 65) gate407).symm
def term408 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term392 A v) (term403 A v)
private theorem gate408 : checkedNodeGate 408 (.add 392 403) = true := by decide +kernel
theorem term408_correct (V : ℕ → ℝ) (h : NodeEquations V) : term408 realArithmetic V = V 408 := by
  rw [term408,term392_correct V h,term403_correct V h]
  exact (h 408 (.add 392 403) gate408).symm
def term409 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term403 A v) (term404 A v)
private theorem gate409 : checkedNodeGate 409 (.mul 403 404) = true := by decide +kernel
theorem term409_correct (V : ℕ → ℝ) (h : NodeEquations V) : term409 realArithmetic V = V 409 := by
  rw [term409,term403_correct V h,term404_correct V h]
  exact (h 409 (.mul 403 404) gate409).symm
def term410 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term394 A v) (term409 A v)
private theorem gate410 : checkedNodeGate 410 (.add 394 409) = true := by decide +kernel
theorem term410_correct (V : ℕ → ℝ) (h : NodeEquations V) : term410 realArithmetic V = V 410 := by
  rw [term410,term394_correct V h,term409_correct V h]
  exact (h 410 (.add 394 409) gate410).symm
def term411 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term399 A v) (term404 A v)
private theorem gate411 : checkedNodeGate 411 (.mul 399 404) = true := by decide +kernel
theorem term411_correct (V : ℕ → ℝ) (h : NodeEquations V) : term411 realArithmetic V = V 411 := by
  rw [term411,term399_correct V h,term404_correct V h]
  exact (h 411 (.mul 399 404) gate411).symm
def term412 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term411 A v) (v 65)
private theorem gate412 : checkedNodeGate 412 (.mul 411 65) = true := by decide +kernel
theorem term412_correct (V : ℕ → ℝ) (h : NodeEquations V) : term412 realArithmetic V = V 412 := by
  rw [term412,term411_correct V h]
  exact (h 412 (.mul 411 65) gate412).symm
def term413 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term397 A v) (term412 A v)
private theorem gate413 : checkedNodeGate 413 (.add 397 412) = true := by decide +kernel
theorem term413_correct (V : ℕ → ℝ) (h : NodeEquations V) : term413 realArithmetic V = V 413 := by
  rw [term413,term397_correct V h,term412_correct V h]
  exact (h 413 (.add 397 412) gate413).symm
def term414 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term398 A v) (term268 A v)
private theorem gate414 : checkedNodeGate 414 (.mul 398 268) = true := by decide +kernel
theorem term414_correct (V : ℕ → ℝ) (h : NodeEquations V) : term414 realArithmetic V = V 414 := by
  rw [term414,term398_correct V h,term268_correct V h]
  exact (h 414 (.mul 398 268) gate414).symm
def term415 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term414 A v) (v 40)
private theorem gate415 : checkedNodeGate 415 (.mul 414 40) = true := by decide +kernel
theorem term415_correct (V : ℕ → ℝ) (h : NodeEquations V) : term415 realArithmetic V = V 415 := by
  rw [term415,term414_correct V h]
  exact (h 415 (.mul 414 40) gate415).symm
def term416 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 54) (term288 A v)
private theorem gate416 : checkedNodeGate 416 (.add 54 288) = true := by decide +kernel
theorem term416_correct (V : ℕ → ℝ) (h : NodeEquations V) : term416 realArithmetic V = V 416 := by
  rw [term416,term288_correct V h]
  exact (h 416 (.add 54 288) gate416).symm
def term417 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term416 A v)
private theorem gate417 : checkedNodeGate 417 (.mul 265 416) = true := by decide +kernel
theorem term417_correct (V : ℕ → ℝ) (h : NodeEquations V) : term417 realArithmetic V = V 417 := by
  rw [term417,term265_correct V h,term416_correct V h]
  exact (h 417 (.mul 265 416) gate417).symm
def term418 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term417 A v) (term95 A v)
private theorem gate418 : checkedNodeGate 418 (.add 417 95) = true := by decide +kernel
theorem term418_correct (V : ℕ → ℝ) (h : NodeEquations V) : term418 realArithmetic V = V 418 := by
  rw [term418,term417_correct V h,term95_correct V h]
  exact (h 418 (.add 417 95) gate418).symm
def term419 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term415 A v) (term418 A v)
private theorem gate419 : checkedNodeGate 419 (.mul 415 418) = true := by decide +kernel
theorem term419_correct (V : ℕ → ℝ) (h : NodeEquations V) : term419 realArithmetic V = V 419 := by
  rw [term419,term415_correct V h,term418_correct V h]
  exact (h 419 (.mul 415 418) gate419).symm
def term420 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 60
private theorem gate420 : checkedNodeGate 420 (.constant (60:ℚ)) = true := by decide +kernel
theorem term420_correct (V : ℕ → ℝ) (h : NodeEquations V) : term420 realArithmetic V = V 420 := by
  rw [term420]
  have hh := h 420 (.constant (60:ℚ)) gate420
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term421 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term420 A v)
private theorem gate421 : checkedNodeGate 421 (.mul 276 420) = true := by decide +kernel
theorem term421_correct (V : ℕ → ℝ) (h : NodeEquations V) : term421 realArithmetic V = V 421 := by
  rw [term421,term276_correct V h,term420_correct V h]
  exact (h 421 (.mul 276 420) gate421).symm
def term422 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term421 A v) (term415 A v)
private theorem gate422 : checkedNodeGate 422 (.mul 421 415) = true := by decide +kernel
theorem term422_correct (V : ℕ → ℝ) (h : NodeEquations V) : term422 realArithmetic V = V 422 := by
  rw [term422,term421_correct V h,term415_correct V h]
  exact (h 422 (.mul 421 415) gate422).symm
def term423 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term422 A v) (v 66)
private theorem gate423 : checkedNodeGate 423 (.mul 422 66) = true := by decide +kernel
theorem term423_correct (V : ℕ → ℝ) (h : NodeEquations V) : term423 realArithmetic V = V 423 := by
  rw [term423,term422_correct V h]
  exact (h 423 (.mul 422 66) gate423).symm
def term424 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term408 A v) (term419 A v)
private theorem gate424 : checkedNodeGate 424 (.add 408 419) = true := by decide +kernel
theorem term424_correct (V : ℕ → ℝ) (h : NodeEquations V) : term424 realArithmetic V = V 424 := by
  rw [term424,term408_correct V h,term419_correct V h]
  exact (h 424 (.add 408 419) gate424).symm
def term425 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term419 A v) (term420 A v)
private theorem gate425 : checkedNodeGate 425 (.mul 419 420) = true := by decide +kernel
theorem term425_correct (V : ℕ → ℝ) (h : NodeEquations V) : term425 realArithmetic V = V 425 := by
  rw [term425,term419_correct V h,term420_correct V h]
  exact (h 425 (.mul 419 420) gate425).symm
def term426 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term410 A v) (term425 A v)
private theorem gate426 : checkedNodeGate 426 (.add 410 425) = true := by decide +kernel
theorem term426_correct (V : ℕ → ℝ) (h : NodeEquations V) : term426 realArithmetic V = V 426 := by
  rw [term426,term410_correct V h,term425_correct V h]
  exact (h 426 (.add 410 425) gate426).symm
def term427 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term415 A v) (term420 A v)
private theorem gate427 : checkedNodeGate 427 (.mul 415 420) = true := by decide +kernel
theorem term427_correct (V : ℕ → ℝ) (h : NodeEquations V) : term427 realArithmetic V = V 427 := by
  rw [term427,term415_correct V h,term420_correct V h]
  exact (h 427 (.mul 415 420) gate427).symm
def term428 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term427 A v) (v 66)
private theorem gate428 : checkedNodeGate 428 (.mul 427 66) = true := by decide +kernel
theorem term428_correct (V : ℕ → ℝ) (h : NodeEquations V) : term428 realArithmetic V = V 428 := by
  rw [term428,term427_correct V h]
  exact (h 428 (.mul 427 66) gate428).symm
def term429 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term413 A v) (term428 A v)
private theorem gate429 : checkedNodeGate 429 (.add 413 428) = true := by decide +kernel
theorem term429_correct (V : ℕ → ℝ) (h : NodeEquations V) : term429 realArithmetic V = V 429 := by
  rw [term429,term413_correct V h,term428_correct V h]
  exact (h 429 (.add 413 428) gate429).symm
def term430 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term414 A v) (term268 A v)
private theorem gate430 : checkedNodeGate 430 (.mul 414 268) = true := by decide +kernel
theorem term430_correct (V : ℕ → ℝ) (h : NodeEquations V) : term430 realArithmetic V = V 430 := by
  rw [term430,term414_correct V h,term268_correct V h]
  exact (h 430 (.mul 414 268) gate430).symm
def term431 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term430 A v) (v 41)
private theorem gate431 : checkedNodeGate 431 (.mul 430 41) = true := by decide +kernel
theorem term431_correct (V : ℕ → ℝ) (h : NodeEquations V) : term431 realArithmetic V = V 431 := by
  rw [term431,term430_correct V h]
  exact (h 431 (.mul 430 41) gate431).symm
def term432 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 55) (term271 A v)
private theorem gate432 : checkedNodeGate 432 (.add 55 271) = true := by decide +kernel
theorem term432_correct (V : ℕ → ℝ) (h : NodeEquations V) : term432 realArithmetic V = V 432 := by
  rw [term432,term271_correct V h]
  exact (h 432 (.add 55 271) gate432).symm
def term433 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term432 A v)
private theorem gate433 : checkedNodeGate 433 (.mul 265 432) = true := by decide +kernel
theorem term433_correct (V : ℕ → ℝ) (h : NodeEquations V) : term433 realArithmetic V = V 433 := by
  rw [term433,term265_correct V h,term432_correct V h]
  exact (h 433 (.mul 265 432) gate433).symm
def term434 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term433 A v) (term270 A v)
private theorem gate434 : checkedNodeGate 434 (.add 433 270) = true := by decide +kernel
theorem term434_correct (V : ℕ → ℝ) (h : NodeEquations V) : term434 realArithmetic V = V 434 := by
  rw [term434,term433_correct V h,term270_correct V h]
  exact (h 434 (.add 433 270) gate434).symm
def term435 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term431 A v) (term434 A v)
private theorem gate435 : checkedNodeGate 435 (.mul 431 434) = true := by decide +kernel
theorem term435_correct (V : ℕ → ℝ) (h : NodeEquations V) : term435 realArithmetic V = V 435 := by
  rw [term435,term431_correct V h,term434_correct V h]
  exact (h 435 (.mul 431 434) gate435).symm
def term436 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 66
private theorem gate436 : checkedNodeGate 436 (.constant (66:ℚ)) = true := by decide +kernel
theorem term436_correct (V : ℕ → ℝ) (h : NodeEquations V) : term436 realArithmetic V = V 436 := by
  rw [term436]
  have hh := h 436 (.constant (66:ℚ)) gate436
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term437 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term436 A v)
private theorem gate437 : checkedNodeGate 437 (.mul 276 436) = true := by decide +kernel
theorem term437_correct (V : ℕ → ℝ) (h : NodeEquations V) : term437 realArithmetic V = V 437 := by
  rw [term437,term276_correct V h,term436_correct V h]
  exact (h 437 (.mul 276 436) gate437).symm
def term438 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term437 A v) (term431 A v)
private theorem gate438 : checkedNodeGate 438 (.mul 437 431) = true := by decide +kernel
theorem term438_correct (V : ℕ → ℝ) (h : NodeEquations V) : term438 realArithmetic V = V 438 := by
  rw [term438,term437_correct V h,term431_correct V h]
  exact (h 438 (.mul 437 431) gate438).symm
def term439 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term438 A v) (v 67)
private theorem gate439 : checkedNodeGate 439 (.mul 438 67) = true := by decide +kernel
theorem term439_correct (V : ℕ → ℝ) (h : NodeEquations V) : term439 realArithmetic V = V 439 := by
  rw [term439,term438_correct V h]
  exact (h 439 (.mul 438 67) gate439).symm
def term440 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term424 A v) (term435 A v)
private theorem gate440 : checkedNodeGate 440 (.add 424 435) = true := by decide +kernel
theorem term440_correct (V : ℕ → ℝ) (h : NodeEquations V) : term440 realArithmetic V = V 440 := by
  rw [term440,term424_correct V h,term435_correct V h]
  exact (h 440 (.add 424 435) gate440).symm
def term441 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term435 A v) (term436 A v)
private theorem gate441 : checkedNodeGate 441 (.mul 435 436) = true := by decide +kernel
theorem term441_correct (V : ℕ → ℝ) (h : NodeEquations V) : term441 realArithmetic V = V 441 := by
  rw [term441,term435_correct V h,term436_correct V h]
  exact (h 441 (.mul 435 436) gate441).symm
def term442 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term426 A v) (term441 A v)
private theorem gate442 : checkedNodeGate 442 (.add 426 441) = true := by decide +kernel
theorem term442_correct (V : ℕ → ℝ) (h : NodeEquations V) : term442 realArithmetic V = V 442 := by
  rw [term442,term426_correct V h,term441_correct V h]
  exact (h 442 (.add 426 441) gate442).symm
def term443 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term431 A v) (term436 A v)
private theorem gate443 : checkedNodeGate 443 (.mul 431 436) = true := by decide +kernel
theorem term443_correct (V : ℕ → ℝ) (h : NodeEquations V) : term443 realArithmetic V = V 443 := by
  rw [term443,term431_correct V h,term436_correct V h]
  exact (h 443 (.mul 431 436) gate443).symm
def term444 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term443 A v) (v 67)
private theorem gate444 : checkedNodeGate 444 (.mul 443 67) = true := by decide +kernel
theorem term444_correct (V : ℕ → ℝ) (h : NodeEquations V) : term444 realArithmetic V = V 444 := by
  rw [term444,term443_correct V h]
  exact (h 444 (.mul 443 67) gate444).symm
def term445 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term429 A v) (term444 A v)
private theorem gate445 : checkedNodeGate 445 (.add 429 444) = true := by decide +kernel
theorem term445_correct (V : ℕ → ℝ) (h : NodeEquations V) : term445 realArithmetic V = V 445 := by
  rw [term445,term429_correct V h,term444_correct V h]
  exact (h 445 (.add 429 444) gate445).symm
def term446 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term430 A v) (term268 A v)
private theorem gate446 : checkedNodeGate 446 (.mul 430 268) = true := by decide +kernel
theorem term446_correct (V : ℕ → ℝ) (h : NodeEquations V) : term446 realArithmetic V = V 446 := by
  rw [term446,term430_correct V h,term268_correct V h]
  exact (h 446 (.mul 430 268) gate446).symm
def term447 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term446 A v) (v 42)
private theorem gate447 : checkedNodeGate 447 (.mul 446 42) = true := by decide +kernel
theorem term447_correct (V : ℕ → ℝ) (h : NodeEquations V) : term447 realArithmetic V = V 447 := by
  rw [term447,term446_correct V h]
  exact (h 447 (.mul 446 42) gate447).symm
def term448 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 56) (term288 A v)
private theorem gate448 : checkedNodeGate 448 (.add 56 288) = true := by decide +kernel
theorem term448_correct (V : ℕ → ℝ) (h : NodeEquations V) : term448 realArithmetic V = V 448 := by
  rw [term448,term288_correct V h]
  exact (h 448 (.add 56 288) gate448).symm
def term449 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term448 A v)
private theorem gate449 : checkedNodeGate 449 (.mul 265 448) = true := by decide +kernel
theorem term449_correct (V : ℕ → ℝ) (h : NodeEquations V) : term449 realArithmetic V = V 449 := by
  rw [term449,term265_correct V h,term448_correct V h]
  exact (h 449 (.mul 265 448) gate449).symm
def term450 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term449 A v) (term95 A v)
private theorem gate450 : checkedNodeGate 450 (.add 449 95) = true := by decide +kernel
theorem term450_correct (V : ℕ → ℝ) (h : NodeEquations V) : term450 realArithmetic V = V 450 := by
  rw [term450,term449_correct V h,term95_correct V h]
  exact (h 450 (.add 449 95) gate450).symm
def term451 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term447 A v) (term450 A v)
private theorem gate451 : checkedNodeGate 451 (.mul 447 450) = true := by decide +kernel
theorem term451_correct (V : ℕ → ℝ) (h : NodeEquations V) : term451 realArithmetic V = V 451 := by
  rw [term451,term447_correct V h,term450_correct V h]
  exact (h 451 (.mul 447 450) gate451).symm
def term452 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 72
private theorem gate452 : checkedNodeGate 452 (.constant (72:ℚ)) = true := by decide +kernel
theorem term452_correct (V : ℕ → ℝ) (h : NodeEquations V) : term452 realArithmetic V = V 452 := by
  rw [term452]
  have hh := h 452 (.constant (72:ℚ)) gate452
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
end Smale7.C07
