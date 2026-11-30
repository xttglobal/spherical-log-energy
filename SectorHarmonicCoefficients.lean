/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DivisorSeriesTail
import SectorTheta
import SectorBernoulli

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def between (l h : ℚ) : RationalBall := ⟨(l+h)/2,(h-l)/2⟩

private theorem between_mem {l h : ℚ} {x : ℝ} (hx : (l:ℝ) ≤ x ∧ x ≤ (h:ℝ)) :
    (between l h).mem x := by
  dsimp [between,RationalBall.mem]
  push_cast
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2]

private def sigmaHorner (k : ℕ) : ℕ → ℕ → RationalBall
  | 0, _ => .point 0
  | n+1, j => (RationalBall.point (σ (k-1) j)).add (nomeBall.mul (sigmaHorner k n (j+1)))

private theorem sigmaHorner_mem (k N j : ℕ) :
    (sigmaHorner k N j).mem (∑ i ∈ range N, (σ (k-1) (j+i):ℝ)*nome^i) := by
  induction N generalizing j with
  | zero => simp [sigmaHorner,RationalBall.mem,RationalBall.point]
  | succ N ih =>
    have h := RationalBall.add_mem (RationalBall.point_mem (σ (k-1) j))
      (RationalBall.mul_mem nome_mem (ih (j+1)))
    push_cast
    have he : (∑ i ∈ range (N+1), (σ (k-1) (j+i):ℝ)*nome^i) =
        (σ (k-1) j:ℝ) + nome*(∑ i ∈ range N,(σ (k-1) (j+1+i):ℝ)*nome^i) := by
      rw [sum_range_succ',mul_sum]
      simp only [Nat.add_zero,pow_zero,mul_one]
      rw [add_comm (σ (k-1) j:ℝ)]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show j+(i+1) = j+1+i by omega,pow_succ]
      ring
    rw [he,sigmaHorner]
    simpa only [Rat.cast_natCast] using h

private def divisorBall (k : ℕ) : RationalBall :=
  (nomeBall.mul (sigmaHorner k 127 1)).add ⟨0,1/10^140⟩

private theorem divisorBall_mem {k : ℕ} (hk : k ≤ 72) : (divisorBall k).mem (divisorSeries k nome) := by
  let S : ℝ := ∑ n ∈ range 127, (σ (k-1) (n+1):ℝ)*nome^(n+1)
  have hfin : (nomeBall.mul (sigmaHorner k 127 1)).mem S := by
    have h := RationalBall.mul_mem nome_mem (sigmaHorner_mem k 127 1)
    apply (show nome*(∑ i ∈ range 127,(σ (k-1) (1+i):ℝ)*nome^i) = S by
      dsimp [S]; rw [mul_sum]; apply sum_congr rfl; intro i _; rw [Nat.add_comm 1 i,pow_succ]; ring) ▸ h
  have herr : (⟨0,1/10^140⟩ : RationalBall).mem (divisorSeries k nome-S) := by
    simpa [S,RationalBall.mem] using divisorSeries_tail hk
  simpa [divisorBall] using RationalBall.add_mem hfin herr

private def factorBall :=
  ((RationalBall.point 2).mul ((between piLo piHi).pow 2)).mul (between sqrt3Lo sqrt3Hi)

private theorem factor_mem : factorBall.mem ((2*π/spacing)^2) := by
  have h := RationalBall.mul_mem (RationalBall.mul_mem (RationalBall.point_mem 2)
    (RationalBall.pow_mem (between_mem pi_interval) 2)) (between_mem sqrt3_interval)
  change factorBall.mem _ at h
  convert h using 1
  rw [div_pow,spacing,Real.sq_sqrt (by positivity)]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

def harmonicBall (i : Fin 12) : RationalBall :=
  let j := 3*(i.val+1)
  let k := 2*j
  let c := (RationalBall.point ((-1:ℚ)^j/(k*k.factorial:ℕ))).mul (factorBall.pow j)
  c.mul ((RationalBall.point (-bernoulliTable[k]!)).add
    ((RationalBall.point (2*k:ℕ)).mul (divisorBall k)))

theorem harmonicBall_mem (i : Fin 12) :
    (harmonicBall i).mem (latticeHarmonic (harmonicOrder i)) := by
  let j := 3*(i.val+1)
  let k := 2*j
  have he : harmonicOrder i = k := by dsimp [harmonicOrder,k,j]; omega
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hk : k ≤ 72 := by dsimp [k,j]; have := i.isLt; omega
  have hB := bernoulliTable_even (show k < 73 by omega) (even_two_mul j)
  have h := RationalBall.mul_mem
    (RationalBall.mul_mem (RationalBall.point_mem ((-1:ℚ)^j/(k*k.factorial:ℕ)))
      (RationalBall.pow_mem factor_mem j))
    (RationalBall.add_mem (RationalBall.point_mem (-bernoulliTable[k]!))
      (RationalBall.mul_mem (RationalBall.point_mem (2*k:ℕ)) (divisorBall_mem hk)))
  rw [he,latticeHarmonic_fourier j hj]
  change (harmonicBall i).mem
    ((-1)^j*(2*π/spacing)^k/((k:ℝ)*k.factorial)*(-(bernoulli k:ℝ)+2*k*divisorSeries k nome))
  rw [hB]
  change (harmonicBall i).mem _ at h
  push_cast at h
  convert h using 1
  rw [← pow_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem harmonic_data : ∀ i : Fin 12,
    let a := harmonicBall i
    let b := Archive.harmonicBounds[i.val]!
    b.lo ≤ a.center-a.error ∧ a.center+a.error ≤ b.hi := by decide +kernel

theorem lattice_harmonics_enclosed (i : Fin 12) :
    Archive.harmonicBounds[i.val]!.contains (latticeHarmonic (harmonicOrder i)) := by
  have h := abs_le.mp (harmonicBall_mem i)
  obtain ⟨hl,hh⟩ := harmonic_data i
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hl' hh'
  constructor <;> linarith only [h.1,h.2,hl',hh']

end SphericalLogEnergy.Sector
