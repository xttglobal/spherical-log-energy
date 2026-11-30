/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialLanguage
import RadialCell
import PressureCalibration
import SectorNode

namespace Smale7.Fast.Profile.PhysicalCells
open LeanCert.Core SphericalLogEnergy SphericalLogEnergy.Sector Real Term

inductive Source where
  | radius | piValue | piInv | distance | vertex | alpha | beta | shift
  | cc (n : ℕ) | sc (n : ℕ)
  | harmonic (k : Fin 12) | cosine (k : Fin 12) | sine (k : Fin 12)

noncomputable def raw (i : Fin 96) (s : ℝ) : Source → ℝ
  | .radius => s
  | .piValue => π
  | .piInv => π⁻¹
  | .distance => inradius^2
  | .vertex => radiusSq
  | .alpha => edgePressure
  | .beta => angleCoefficient
  | .shift => coreShift
  | .cc n => cosinePolynomial.coeff n
  | .sc n => thetaPolynomial.coeff n
  | .harmonic k => latticeHarmonic (harmonicOrder k)
  | .cosine k => cos (phase (Gauss.node i) k)
  | .sine k => sin (phase (Gauss.node i) k)

def archiveBox (b : Archive.Endpoints) : IntervalRat :=
  roundBox ⟨min b.lo b.hi,max b.lo b.hi,(min_le_left ..).trans (le_max_left ..)⟩

theorem mem_archiveBox {b : Archive.Endpoints} {x : ℝ} (hx : b.contains x) : x∈archiveBox b := by
  apply mem_roundBox
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr (min_le_left ..)).trans hx.1,hx.2.trans ((Rat.cast_le (K:=ℝ)).mpr (le_max_right ..))⟩

def inputBox (D : IntervalRat) : Source → IntervalRat
  | .radius => D
  | .piValue => archiveBox Archive.piBounds
  | .piInv => archiveBox Archive.sigma2Bounds
  | .distance => archiveBox Archive.d2Bounds
  | .vertex => archiveBox Archive.r2Bounds
  | .alpha => archiveBox Archive.alphaBounds
  | .beta => archiveBox Archive.betaBounds
  | .shift => archiveBox Archive.CBounds
  | .cc n => if n<13 then archiveBox Archive.ccBounds[n]! else IntervalRat.singleton 0
  | .sc n => if n<9 then archiveBox Archive.scBounds[n]! else IntervalRat.singleton 0
  | .harmonic k => archiveBox Archive.harmonicBounds[k.val]!
  | .cosine _ | .sine _ => ⟨-1,1,by decide⟩

theorem raw_mem (i : Fin 96) {D : IntervalRat} {s : ℝ} (hs : s∈D) (a : Source) : raw i s a∈inputBox D a := by
  cases a with
  | radius => exact hs
  | piValue => exact mem_archiveBox geometric_constants_enclosed.1
  | piInv => simpa [raw,inputBox,one_div] using mem_archiveBox geometric_constants_enclosed.2.2.2
  | distance => exact mem_archiveBox geometric_constants_enclosed.2.1
  | vertex => exact mem_archiveBox geometric_constants_enclosed.2.2.1
  | alpha => exact mem_archiveBox physicalCalibrationEnclosures.alpha
  | beta => exact mem_archiveBox physicalCalibrationEnclosures.beta
  | shift => exact mem_archiveBox physicalCalibrationEnclosures.shift
  | harmonic k => exact mem_archiveBox (lattice_harmonics_enclosed k)
  | cosine k =>
    change ((-1:ℚ):ℝ)≤_ ∧ _≤((1:ℚ):ℝ)
    simpa only [raw,Rat.cast_neg,Rat.cast_one] using And.intro (Real.neg_one_le_cos _) (Real.cos_le_one (phase (Gauss.node i) k))
  | sine k =>
    change ((-1:ℚ):ℝ)≤_ ∧ _≤((1:ℚ):ℝ)
    simpa only [raw,Rat.cast_neg,Rat.cast_one] using And.intro (Real.neg_one_le_sin _) (Real.sin_le_one (phase (Gauss.node i) k))
  | cc n =>
    simp only [inputBox,raw,cosinePolynomial_coeff]
    split_ifs with h
    · exact mem_archiveBox (edge_cosine_enclosed ⟨n,h⟩)
    · simpa using IntervalRat.mem_singleton 0
  | sc n =>
    simp only [inputBox,raw]
    split_ifs with h
    · exact mem_archiveBox (edge_theta_enclosed ⟨n,h⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := thetaPolynomial_degree; omega)]
      simpa using IntervalRat.mem_singleton 0

def sourceJet (A : Ops α) (m : Source→α) (a : Source) : J α :=
  match a with
  | .radius => A.input (m a)
  | _ => A.lift (m a)

theorem source_reg (D : IntervalRat) (i : Fin 96) (a : Source) :
    Smooth D.toSet (fun s => sourceJet reals (raw i s) a) := by
  cases a <;> first | exact smooth_input _ | exact smooth_lift _ _

theorem source_encl (D : IntervalRat) (i : Fin 96) (a : Source) {s : ℝ} (hs : s∈D) :
    InJ (sourceJet reals (raw i s) a) (sourceJet boxes (inputBox D) a) := by
  have h := raw_mem i hs a
  cases a <;> first | exact in_input h | exact in_lift h

@[simp] theorem source_val (A : Ops α) (m : Source→α) (a : Source) : (sourceJet A m a).v=m a := by cases a <;> rfl

namespace Term
@[simp] theorem scalar_var (a : ι) (m : ι→ℝ) : (var a).scalar reals m=m a := rfl
@[simp] theorem scalar_rat (q : ℚ) (m : ι→ℝ) : (rat q).scalar reals m=(q:ℝ) := rfl
@[simp] theorem scalar_inv (a : Term ι) (m : ι→ℝ) : a.inv.scalar reals m=(a.scalar reals m)⁻¹ := rfl
@[simp] theorem scalar_log (a : Term ι) (m : ι→ℝ) : a.log.scalar reals m=Real.log (a.scalar reals m) := rfl
@[simp] theorem scalar_neg' (a : Term ι) (m : ι→ℝ) : a.neg.scalar reals m= -(a.scalar reals m) := rfl
@[simp] theorem scalar_add (a b : Term ι) (m : ι→ℝ) :
    (a+b).scalar reals m=a.scalar reals m+b.scalar reals m := rfl
@[simp] theorem scalar_sub (a b : Term ι) (m : ι→ℝ) :
    (a-b).scalar reals m=a.scalar reals m-b.scalar reals m := by change _+ -_= _; ring
@[simp] theorem scalar_neg (a : Term ι) (m : ι→ℝ) : (-a).scalar reals m= -a.scalar reals m := rfl
@[simp] theorem scalar_mul (a b : Term ι) (m : ι→ℝ) :
    (a*b).scalar reals m=a.scalar reals m*b.scalar reals m := rfl
@[simp] theorem scalar_ofNat (n : ℕ) (m : ι→ℝ) :
    (OfNat.ofNat n : Term ι).scalar reals m = (n:ℝ) := by change (((n:ℚ):ℝ))=n; simp
@[simp] theorem scalar_zero (m : ι→ℝ) : (0 : Term ι).scalar reals m=0 := Rat.cast_zero
@[simp] theorem scalar_one (m : ι→ℝ) : (1 : Term ι).scalar reals m=1 := Rat.cast_one
@[simp] theorem scalar_two (m : ι→ℝ) : (2 : Term ι).scalar reals m=2 := by
  change ((2:ℚ):ℝ)=2; norm_num

def hornerCode (f : ℕ→Term ι) (s : Term ι) : ℕ → ℕ → Term ι
  | j,0 => f j
  | j,n+1 => hornerCode f s (j+1) n*s+f j

@[simp] theorem scalar_horner (f : ℕ → Term ι) (s : Term ι) (m : ι→ℝ) (j n : ℕ) :
    (hornerCode f s j n).scalar reals m = Sector.horner (fun k => (f k).scalar reals m) (s.scalar reals m) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [hornerCode,scalar_add,scalar_mul,ih,Sector.horner]
end Term

inductive Base where
  | src (a : Source)
  | edge | slope | logRadius

def baseCode : Base → Term Source
  | .src a => var a
  | .logRadius => (var .radius).log
  | .edge =>
    let prod (s : Term Source) : Term Source :=
      let c := hornerCode (fun j => var (.cc j)) (s-var .distance) 0 12
      c*hornerCode (fun j => var (.sc j)) (pow c 2) 0 8
    let ratio : Term Source := prod (var .radius)*(prod (var .vertex)).inv
    Term.neg ratio.log + var .piValue*(var .radius-var .vertex)
  | .slope =>
    let arg : Term Source := var .radius-var .distance
    let c := hornerCode (fun j => var (.cc j)) arg 0 12
    let dc := hornerCode (fun j => rat (j+1:ℕ)*var (.cc (j+1))) arg 0 11
    let t := hornerCode (fun j => var (.sc j)) (pow c 2) 0 8
    let dt := hornerCode (fun j => rat (j+1:ℕ)*var (.sc (j+1))) (pow c 2) 0 7
    var .piValue-dc*(c.inv+2*c*dt*t.inv)

noncomputable def actual (i : Fin 96) (s : ℝ) : Base → ℝ
  | .src a => raw i s a
  | .edge => latticeModel.edgeTrace s
  | .slope => latticeModel.edgeTraceSlope s
  | .logRadius => Real.log s

theorem base_correct (i : Fin 96) (s : ℝ) (b : Base) :
    (baseCode b).scalar reals (raw i s)=actual i s b := by
  cases b with
  | src a => rfl
  | logRadius => rfl
  | edge =>
    rw [show actual i s .edge=physicalParameters.trace s from (physical_trace s).symm]
    simp [baseCode,NodeParameters.trace,NodeParameters.product,physicalParameters,raw,div_eq_mul_inv]
  | slope =>
    rw [show actual i s .slope=physicalParameters.slope s from (physical_slope s).symm]
    simp [baseCode,NodeParameters.slope,differentiatedHorner,physicalParameters,raw,div_eq_mul_inv]

end Smale7.Fast.Profile.PhysicalCells
