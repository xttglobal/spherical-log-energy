/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudePressure
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace SphericalLogEnergy.Latitude
open Set Real Finset

/-- Equal-area coarse bulk bands with integral multiplicities. At scale m
a band has m times as many rows and m times as many sites per row. Each
polar cap has (m*capRows)^2 sites on odd-count rows. -/
structure LatitudePlan where
  bands : ℕ
  capRows : ℕ
  scale : ℕ
  areaUnits : ℕ
  count : Fin bands → ℕ
  rows : Fin bands → ℕ
  bands_pos : 0<bands
  capRows_pos : 0<capRows
  scale_pos : 0<scale
  areaUnits_pos : 0<areaUnits
  count_pos : ∀ i, 0<count i
  rows_pos : ∀ i, 0<rows i
  mass : ∀ i, rows i*count i = areaUnits
  total : 2*capRows^2+bands*areaUnits=scale^2

def LatitudePlan.left (P : LatitudePlan) (i : ℕ) : ℝ :=
  ((P.capRows:ℝ)^2+(i:ℝ)*P.areaUnits)/(P.scale:ℝ)^2

def LatitudePlan.capMass (P : LatitudePlan) : ℝ := 2*(P.capRows:ℝ)^2/(P.scale:ℝ)^2

def LatitudePlan.Accurate (P : LatitudePlan) (K η : ℝ) : Prop :=
  ∀ i : Fin P.bands, ∀ v ∈ Icc (P.left i.val) (P.left (i.val+1)),
    |(P.count i:ℝ)/((P.scale:ℝ)*sqrt (v*(1-v))) - K| ≤ η

private theorem sqrt_weight_lower {c x : ℝ} (hc : 0<c) (hx : c≤x) (hx' : x≤1-c) :
    c ≤ sqrt (x*(1-x)) := by
  apply (le_sqrt (by positivity) (mul_nonneg (hc.le.trans hx) (by linarith))).mpr
  calc
    c^2 = c*c := sq c
    _ ≤ x*(1-x) := mul_le_mul hx (by linarith) hc.le (hc.le.trans hx)

private theorem sqrt_weight_variation {c x y : ℝ} (hc : 0<c)
    (hx : x ∈ Icc c (1-c)) (hy : y ∈ Icc c (1-c)) :
    |sqrt (x*(1-x))-sqrt (y*(1-y))| *c ≤ |x-y| := by
  let u := sqrt (x*(1-x))
  let v := sqrt (y*(1-y))
  have hu : c≤u := sqrt_weight_lower hc hx.1 hx.2
  have hv : c≤v := sqrt_weight_lower hc hy.1 hy.2
  have su : u^2=x*(1-x) := sq_sqrt (mul_nonneg (hc.le.trans hx.1) (by linarith [hx.2]))
  have sv : v^2=y*(1-y) := sq_sqrt (mul_nonneg (hc.le.trans hy.1) (by linarith [hy.2]))
  have b : |1-x-y|≤1 := abs_le.mpr ⟨by linarith [hx.2,hy.2],by linarith [hx.1,hy.1]⟩
  calc
    |u-v| *c ≤ |u-v| *(u+v) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |(u-v)*(u+v)| := by rw [abs_mul,abs_of_nonneg (show 0≤u+v by linarith)]
    _ = |(x-y)*(1-x-y)| := congrArg abs (by nlinarith only [su,sv])
    _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) b

private theorem choose_band_count {c x v K η : ℝ} (hc : 0<c) (hK : 0<K) (he : 0<η)
    (hx : x∈Icc c (1-c)) (hv : v∈Icc c (1-c)) (L : ℕ) (hL : 0<L)
    (large : 1/(L:ℝ) ≤ η*c/2) (fine : |x-v|≤η*c^2/(2*K)) :
    let a := ⌈(L:ℝ)*K*sqrt (x*(1-x))⌉₊
    |(a:ℝ)/((L:ℝ)*sqrt (v*(1-v)))-K|≤η := by
  let u := sqrt (x*(1-x))
  let w := sqrt (v*(1-v))
  let a := ⌈(L:ℝ)*K*u⌉₊
  have u0 : c≤u := sqrt_weight_lower hc hx.1 hx.2
  have w0 : c≤w := sqrt_weight_lower hc hv.1 hv.2
  have L0 : 0<(L:ℝ) := by exact_mod_cast hL
  have hlow := Nat.le_ceil ((L:ℝ)*K*u)
  have hhigh := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg L0.le hK.le) (hc.le.trans u0))
  have rounding : |(a:ℝ)/L-K*u| ≤ 1/(L:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ L0).mpr (by change _ ≤ (a:ℝ); nlinarith only [hlow])))]
    apply (le_div_iff₀ L0).mpr
    rw [sub_mul,div_mul_cancel₀ _ L0.ne']
    change _ ≤ _
    dsimp [a]; nlinarith only [hhigh.le]
  have var := (sqrt_weight_variation hc hx hv).trans fine
  change |u-w| *c ≤ _ at var
  have var' : K* |u-w| ≤ η*c/2 := by
    have e := (le_div_iff₀ (mul_pos (by norm_num) hK)).mp var
    apply (le_of_mul_le_mul_right (a:=c) ?_ hc)
    nlinarith only [e]
  have d : |(a:ℝ)/L-K*w| ≤ η*c := by
    calc
      _ ≤ |(a:ℝ)/L-K*u|+|K*u-K*w| := abs_sub_le .. 
      _ ≤ _ := by rw [←mul_sub,abs_mul,abs_of_pos hK]; linarith only [rounding,large,var']
  change |(a:ℝ)/((L:ℝ)*w)-K|≤η
  rw [show (a:ℝ)/((L:ℝ)*w)-K=((a:ℝ)/L-K*w)/w by field_simp [L0.ne',(hc.trans_le w0).ne'] <;> ring,
    abs_div,abs_of_pos (hc.trans_le w0)]
  exact (div_le_iff₀ (hc.trans_le w0)).mpr (d.trans (mul_le_mul_of_nonneg_left w0 he.le))

private def packedPlan (q s L : ℕ) (hq : 2≤q) (hs : 0<s) (hL : 0<L)
    (a : Fin s → ℕ) (ha : ∀ i, 0<a i) : LatitudePlan := by
  classical
  let B := q^2-2
  let E := q^2*s
  let U := ∏ i, a i
  let C := E*L*U
  let D := q*C
  let W := q^2*E*L^2*U^2*B
  have q0 : 0<q := by omega
  have q2 : 2≤q^2 := by nlinarith
  have bp : 0<B := by
    have : 2<q^2 := by nlinarith
    exact Nat.sub_pos_of_lt this
  have ep : 0<E := by dsimp [E]; positivity
  have up : 0<U := prod_pos fun i _ => ha i
  have cp : 0<C := by dsimp [C]; positivity
  refine {
    bands := s
    capRows := C
    scale := D
    areaUnits := W
    count := fun i => q*E*U*a i
    rows := fun i => q*L^2*B*∏ j ∈ univ.erase i, a j
    bands_pos := hs
    capRows_pos := cp
    scale_pos := Nat.mul_pos q0 cp
    areaUnits_pos := by dsimp [W]; positivity
    count_pos := fun i => by have := ha i; positivity
    rows_pos := fun i => Nat.mul_pos (by positivity) (prod_pos fun j _ => ha j)
    mass := fun i => ?_
    total := ?_ }
  · have pr : (∏ j ∈ univ.erase i, a j)*a i = U := prod_erase_mul _ _ (mem_univ i)
    dsimp only [W]
    calc _ = q^2*E*L^2*U*((∏ j ∈ univ.erase i,a j)*a i)*B := by ring
         _ = _ := by rw [pr]; ring
  · have sw : s*W=C^2*B := by dsimp only [W,C,E]; ring
    rw [sw,show 2*C^2+C^2*B=C^2*(B+2) by ring,show B+2=q^2 from Nat.sub_add_cancel q2]
    dsimp only [D]; ring

private theorem packed_left (q s L : ℕ) (hq : 2≤q) (hs : 0<s) (hL : 0<L)
    (a : Fin s → ℕ) (ha : ∀ i, 0<a i) (i : ℕ) :
    (packedPlan q s L hq hs hL a ha).left i =
    1/(q:ℝ)^2+(i:ℝ)*(((q:ℝ)^2-2)/((q:ℝ)^2*s)) := by
  have hq2 : 2≤q^2 := by nlinarith
  have up : 0 < ∏ j, a j := prod_pos fun j _ => ha j
  have q0 : (q:ℝ) ≠ 0 := by positivity
  have s0 : (s:ℝ) ≠ 0 := by positivity
  have l0 : (L:ℝ) ≠ 0 := by positivity
  have u0 : ((∏ j, a j:ℕ):ℝ) ≠ 0 := by positivity
  simp only [LatitudePlan.left,packedPlan,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hq2,Nat.cast_ofNat]
  field_simp [q0,s0,l0,u0] <;> ring

private theorem packed_aspect (q s L : ℕ) (hq : 2≤q) (hs : 0<s) (hL : 0<L)
    (a : Fin s → ℕ) (ha : ∀ i, 0<a i) (i : Fin s) (v : ℝ) :
    let P := packedPlan q s L hq hs hL a ha
    (P.count i:ℝ)/((P.scale:ℝ)*sqrt (v*(1-v))) = (a i:ℝ)/((L:ℝ)*sqrt (v*(1-v))) := by
  have up : 0 < ∏ j, a j := prod_pos fun j _ => ha j
  have q0 : (q:ℝ) ≠ 0 := by positivity
  have s0 : (s:ℝ) ≠ 0 := by positivity
  have l0 : (L:ℝ) ≠ 0 := by positivity
  have u0 : ((∏ j, a j:ℕ):ℝ) ≠ 0 := by positivity
  dsimp only [packedPlan]
  simp only [Nat.cast_mul,Nat.cast_pow]
  by_cases h : sqrt (v*(1-v))=0
  · simp [h]
  · field_simp [q0,s0,l0,u0,h] <;> ring

/-- For every pair of tolerances there is an integral plan with arbitrarily
small caps and uniformly near-triangular aspect throughout every bulk band. -/
theorem exists_accurate_latitude_plan {K η δ : ℝ} (hK : 0<K) (he : 0<η) (hd : 0<δ) :
    ∃ P : LatitudePlan, P.capMass < δ ∧ P.Accurate K η := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 (2/δ))
  have q2r : (2:ℝ)<q := (le_max_left ..).trans_lt hq
  have hqn : 2≤q := by exact_mod_cast q2r.le
  have q0 : (0:ℝ)<q := by linarith
  let c : ℝ := 1/(q:ℝ)^2
  have hc : 0<c := by unfold c; positivity
  have small : 2*c<δ := by
    have h := (div_lt_iff₀ hd).mp ((le_max_right ..).trans_lt hq)
    dsimp [c]
    rw [mul_one_div,div_lt_iff₀ (sq_pos_of_pos q0)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (q:ℝ)≤(q:ℝ)^2 by nlinarith)) hd.le]
  have room : 2*c<1 := by
    dsimp [c]; rw [mul_one_div,div_lt_one (sq_pos_of_pos q0)]; nlinarith
  obtain ⟨s,hs⟩ := exists_nat_gt (2*K/(η*c^2))
  have s0 : (0:ℝ)<s := (by positivity : 0<2*K/(η*c^2)).trans hs
  have sn : 0<s := by exact_mod_cast s0
  obtain ⟨L,hL⟩ := exists_nat_gt (2/(η*c))
  have l0 : (0:ℝ)<L := (by positivity : 0<2/(η*c)).trans hL
  have ln : 0<L := by exact_mod_cast l0
  have large : 1/(L:ℝ)≤η*c/2 := (div_le_iff₀ l0).mpr (by
    have := (div_lt_iff₀ (mul_pos he hc)).mp hL; nlinarith)
  let w : ℝ := (1-2*c)/s
  have wpos : 0<w := div_pos (by linarith) s0
  have cover : (s:ℝ)*w=1-2*c := by dsimp [w]; field_simp
  have fine : w ≤ η*c^2/(2*K) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hK)).mpr
    apply le_of_mul_le_mul_left (a:=(s:ℝ)) _ s0
    have h := (div_lt_iff₀ (mul_pos he (sq_pos_of_pos hc))).mp hs
    nlinarith only [h.le,congrArg (·*(2*K)) cover,mul_nonneg (mul_nonneg hc.le hK.le) (by norm_num : (0:ℝ)≤4)]
  let x (i : Fin s) := c+(i.val:ℝ)*w
  have xmem (i : Fin s) : x i ∈ Icc c (1-c) := by
    have iLE : (i.val:ℝ)≤s := by exact_mod_cast i.isLt.le
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) wpos.le),
      by dsimp only [x]; linarith [mul_le_mul_of_nonneg_right iLE wpos.le]⟩
  let a (i : Fin s) := ⌈(L:ℝ)*K*sqrt (x i*(1-x i))⌉₊
  have ap i : 0<a i := Nat.ceil_pos.mpr (mul_pos (mul_pos l0 hK)
    (hc.trans_le (sqrt_weight_lower hc (xmem i).1 (xmem i).2)))
  let P := packedPlan q s L hqn sn ln a ap
  have endpoints (j : ℕ) : P.left j = c+(j:ℝ)*w := by
    rw [packed_left]; dsimp only [c,w]; field_simp [q0.ne',s0.ne'] <;> ring
  refine ⟨P,?_,fun i v hv => ?_⟩
  · have e := endpoints 0
    simp only [LatitudePlan.left,Nat.cast_zero,zero_mul,add_zero,zero_add] at e
    dsimp only [LatitudePlan.capMass]; rw [mul_div_assoc,e]; exact small
  · rw [endpoints,endpoints] at hv
    have hval : v∈Icc c (1-c) := by
      have iLE : ((i.val:ℝ)+1)≤s := by exact_mod_cast i.isLt
      refine ⟨(xmem i).1.trans hv.1,?_⟩
      have := mul_le_mul_of_nonneg_right iLE wpos.le
      push_cast at hv
      linarith [hv.2]
    have within : |x i-v| ≤ w := by
      rw [abs_of_nonpos (sub_nonpos.mpr hv.1)]
      change -(c+(i.val:ℝ)*w-v) ≤ w
      push_cast at hv
      linarith [hv.2]
    rw [packed_aspect]
    exact choose_band_count hc hK he (xmem i) hval L ln large (within.trans fine)

end SphericalLogEnergy.Latitude
