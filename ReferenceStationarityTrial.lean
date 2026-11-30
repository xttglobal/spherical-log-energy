/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityPath

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology

def angleFactor (v : Variation) (t : ℝ) := (6*w v t/π)^2
def mappedAngle (v : Variation) (t θ : ℝ) := π*((θ-m v t)/w v t)/6
def mappedSlope (v : Variation) (t : ℝ) := π/(6*w v t)
def regularModes (v : Variation) (t r θ : ℝ) :=
  (1-angleFactor v t)*reField r (π/6)+angleFactor v t*reField r (mappedAngle v t θ)

def correction (v : Variation) (p : ℝ × ℝ) :=
  let l := L v p.1 p.2
  (edgeTrace l-singularRadial l-coreShift-regularModes v p.1 l p.2)/l^2

def regular (v : Variation) (p : X) :=
  coreShift+regularModes v p.1 p.2.1 p.2.2 + p.2.1^2*correction v (p.1,p.2.2)

def valid (v : Variation) (p : X) : Prop :=
  w v p.1 ≠ 0 ∧ cos p.2.2 ≠ 0 ∧ 0<L v p.1 p.2.2 ∧ L v p.1 p.2.2<spacing ∧ |p.2.1|<spacing

theorem path_valid (v : Variation) {p : ParameterRectangle} (hp : p∈rectangle) :
    valid v (spatial v (0,p)) := by
  obtain ⟨_,hc,hl,hb,hr⟩ := path_interval v hp
  exact ⟨by simp [spatial,w,pi_ne_zero],hc.ne',hl,hb.trans_lt clip_below_spacing,hr⟩

theorem valid_open (v : Variation) : IsOpen {p | valid v p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have ⟨ww,c,l0,ls,rr⟩ := hp
  have cw : ContinuousAt (fun q : X => w v q.1) p := by unfold w; fun_prop
  have cc : ContinuousAt (fun q : X => cos q.2.2) p := by fun_prop
  have cl : ContinuousAt (fun q : X => L v q.1 q.2.2) p := by unfold L sectorLength d; fun_prop (disch:=assumption)
  have cr : ContinuousAt (fun q : X => |q.2.1|) p := by fun_prop
  filter_upwards [cw.eventually_ne ww,cc.eventually_ne c,continuousAt_const.eventually_lt cl l0,
    cl.eventually_lt continuousAt_const ls,cr.eventually_lt continuousAt_const rr] with q h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4,h5⟩

theorem regular_eq (v : Variation) {t r θ : ℝ} (h : valid v (t,r,θ)) :
    regular v (t,r,θ) = trialRegular (d v t) (m v t) (w v t) r θ := by
  have lr : |L v t θ| < spacing := by rw [abs_of_pos h.2.2.1]; exact h.2.2.2.1
  change |sectorLength (d v t) θ| < spacing at lr
  rw [trialRegular,stationarity_harmonics_polar h.2.2.2.2,stationarity_harmonics_polar lr]
  unfold regular correction regularModes reField mappedAngle angleFactor L
  ring

theorem regularModes_smooth {v : Variation} {p : X} (ww : w v p.1≠0) (hr : |p.2.1|<spacing) :
    ContDiffAt ℝ ⊤ (fun q : X => regularModes v q.1 q.2.1 q.2.2) p := by
  have smooth (θ : X → ℝ) (hθ : ContDiffAt ℝ ⊤ θ p) :
      ContDiffAt ℝ ⊤ (fun q : X => reField q.2.1 (θ q)) p :=
    by
      have cr : ContDiffAt ℝ ⊤ (fun q : X => q.2.1) p := by fun_prop
      have z := (polar_field_smooth (θ:=θ p) hr).comp p (cr.prodMk hθ)
      exact Complex.reCLM.contDiff.contDiffAt.comp p z
  have c₁ := smooth (fun _ => π/6) contDiffAt_const
  have c₂ := smooth (fun q => mappedAngle v q.1 q.2.2) (by unfold mappedAngle m w at *; fun_prop (disch:=assumption))
  unfold regularModes angleFactor w; fun_prop

theorem correction_smooth {v : Variation} {p : ℝ × ℝ} (ww : w v p.1≠0) (c : cos p.2 ≠0)
    (l0 : 0<L v p.1 p.2) (ls : L v p.1 p.2<spacing) : ContDiffAt ℝ ⊤ (correction v) p := by
  have cl : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => L v q.1 q.2) p := by
    unfold L sectorLength d; fun_prop (disch:=assumption)
  have e := (edgeTrace_smoothAt l0 ls).comp p cl
  have modes := (regularModes_smooth (p:=(p.1,L v p.1 p.2,p.2)) ww (by simpa [abs_of_pos l0] using ls)).comp p
    (contDiffAt_fst.prodMk (cl.prodMk contDiffAt_snd))
  have σ : ContDiffAt ℝ ⊤ singularRadial (L v p.1 p.2) := by unfold singularRadial; fun_prop (disch:=exact l0.ne')
  exact (((e.sub (σ.comp p cl)).sub contDiffAt_const).sub modes).div (cl.pow 2) (pow_ne_zero _ l0.ne')

theorem regular_smooth {v : Variation} {p : X} (h : valid v p) : ContDiffAt ℝ ⊤ (regular v) p := by
  have cc := (correction_smooth (p:=(p.1,p.2.2)) h.1 h.2.1 h.2.2.1 h.2.2.2.1).comp p
    (contDiffAt_fst.prodMk (contDiffAt_snd.comp p contDiffAt_snd))
  exact (contDiffAt_const.add (regularModes_smooth h.1 h.2.2.2.2)).add
    (((contDiffAt_fst.comp p contDiffAt_snd).pow 2).mul cc)

def er : X := (0,1,0)
def eθ : X := (0,0,1)
def et : X := (1,0,0)
def radial (v : Variation) (p : X) := fderiv ℝ (regular v) p er
def angular (v : Variation) (p : X) :=
  -angleFactor v p.1*mappedSlope v p.1*(polarSlope p.2.1 (mappedAngle v p.1 p.2.2)).im +
    p.2.1*ds (correction v) (p.1,p.2.2)

theorem angular_deriv {v : Variation} {t r θ : ℝ} (h : valid v (t,r,θ)) :
    HasDerivAt (fun a => regular v (t,r,a)) (r*angular v (t,r,θ)) θ := by
  have mapped : HasDerivAt (mappedAngle v t) (mappedSlope v t) θ := by
    apply (((((hasDerivAt_id θ).sub_const (m v t)).div_const (w v t)).const_mul π).div_const 6).congr_deriv
    unfold mappedSlope; ring
  have a := polar_re_derivative (hasDerivAt_const θ r) mapped h.2.2.2.2
  have b := (correction_smooth (p:=(t,θ)) h.1 h.2.1 h.2.2.1 h.2.2.2.1).differentiableAt (by simp)
  have c := b.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  have field := ((a.const_mul (angleFactor v t)).const_add ((1-angleFactor v t)*reField r (π/6))).const_add coreShift
  apply (field.add (c.const_mul (r^2))).congr_deriv
  change _ = r*angular v (t,r,θ)
  dsimp [angular,ds,partialAlong]; ring

theorem radial_deriv {v : Variation} {t r θ : ℝ} (h : valid v (t,r,θ)) :
    HasDerivAt (fun a => regular v (t,a,θ)) (radial v (t,r,θ)) r :=
  by
    have der : HasFDerivAt (regular v) (fderiv ℝ (regular v) (t,r,θ)) (t,r,θ) := (regular_smooth h).differentiableAt (by simp) |>.hasFDerivAt
    exact der.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ)))

theorem angular_smooth {v : Variation} {p : X} (h : valid v p) : ContDiffAt ℝ ⊤ (angular v) p := by
  have θ : ContDiffAt ℝ ⊤ (fun q : X => mappedAngle v q.1 q.2.2) p := by
    have := h.1; unfold mappedAngle w m at *; fun_prop (disch:=assumption)
  have z := (polar_slope_smooth (θ:=mappedAngle v p.1 p.2.2) h.2.2.2.2).comp p
    ((contDiffAt_fst.comp p contDiffAt_snd).prodMk θ)
  have c := (partial_smooth (correction_smooth (p:=(p.1,p.2.2)) h.1 h.2.1 h.2.2.1 h.2.2.2.1) (0,1)).comp p
    (contDiffAt_fst.prodMk (contDiffAt_snd.comp p contDiffAt_snd))
  have w0 := h.1
  have za : ContDiffAt ℝ ⊤ (fun q : X => (polarSlope q.2.1 (mappedAngle v q.1 q.2.2)).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p z
  have ca : ContDiffAt ℝ ⊤ (fun q : X => ds (correction v) (q.1,q.2.2)) p := c
  have wn : 6 * w v p.1 ≠ 0 := mul_ne_zero (by norm_num) w0
  unfold angular angleFactor mappedSlope w at *
  fun_prop (disch:=assumption)

end SphericalLogEnergy.Sector.Stationarity
