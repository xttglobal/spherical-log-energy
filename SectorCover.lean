/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorBounds

noncomputable section

namespace SphericalLogEnergy.Sector

open Real

structure Box where
  dl : ℚ
  dh : ℚ
  ml : ℚ
  mh : ℚ
  wl : ℚ
  wh : ℚ
  deriving DecidableEq

def Box.Contains (b : Box) (d m w : ℝ) : Prop :=
  b.dl ≤ d ∧ d ≤ b.dh ∧ b.ml ≤ m ∧ m ≤ b.mh ∧ b.wl ≤ w ∧ w ≤ b.wh

def rootBox : Box :=
  ⟨1270441999115995/4503599627370496, 2794047797787593/4503599627370496,
    0, 4998995586381251/4503599627370496, 0, 4998995586381251/4503599627370496⟩

def localBox : Box := ⟨0.5372, 0.5374, 0, 0.0003, 0.5232, 0.5239⟩

theorem root_contains {d m w : ℝ} (h : Admissible d m w) : rootBox.Contains d m w := by
  have hr := radius_enclosure
  have hm := h.midpoint
  have hw := h.width
  have hangle := h.angle_bound
  have hd : d ≤ clipRadius := h.clipped.trans (by
    have := mul_le_mul_of_nonneg_left (cos_le_one (m+w)) (by linarith [hr.1] : 0 ≤ clipRadius)
    simpa using this)
  norm_num [Box.Contains, rootBox]
  exact ⟨separation_radius_lower.trans h.distance, by linarith [hr.2], hm, by linarith,
    hw, by linarith⟩

theorem local_contains_reference_neighborhood {d m w : ℝ} (h : localBox.Contains d m w) :
    |d - sqrt (2/sqrt 3)/2| ≤ 0.0005 ∧ |m| ≤ 0.0005 ∧ |w-π/6| ≤ 0.0005 := by
  norm_num [localBox, Box.Contains] at h
  have hlo : 1.73205 ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have hhi : sqrt 3 ≤ 1.73206 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have ha : 1.07456 ≤ sqrt (2/sqrt 3) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hb : sqrt (2/sqrt 3) ≤ 1.07458 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith
  rcases h with ⟨_,_,_,_,_,_⟩
  simp only [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith [pi_lt_d6], by linarith [pi_gt_d6]⟩⟩

def Box.excluded (b : Box) : Bool :=
  decide ((111/100) < b.ml+b.wl ∨
    (0 ≤ b.ml+b.wl ∧ 0 ≤ b.dl ∧ (384901/1000000) * cosUpper (b.ml+b.wl)^2 < b.dl^2) ∨
    (-(111/100) ≤ b.ml-b.wh ∧ 2*(3141593/1000000)*b.dh^2 < 1+sinLower (b.ml-b.wh)))

theorem excluded_sound (b : Box) {d m w : ℝ} (hb : b.Contains d m w)
    (he : b.excluded = true) : ¬ Admissible d m w := by
  intro h
  rcases hb with ⟨hdl, hdh, hml, hmh, hwl, hwh⟩
  have hπ := pi_gt_d2
  have hr := radiusSq_bounds
  have hr0 := radius_enclosure.1
  have hpos : 0 ≤ d := (by positivity : 0 ≤ 1 / sqrt π / 2).trans h.distance
  simp only [Box.excluded, decide_eq_true_eq] at he
  rcases he with ha | ⟨ha, hd, hbad⟩ | ⟨ha, hbad⟩
  · have hc : ((111/100):ℝ) < (b.ml:ℝ)+b.wl := by simpa using (Rat.cast_lt (K := ℝ)).2 ha
    linarith [h.angle_bound]
  · have ht : 0 ≤ (b.ml:ℝ)+b.wl := by exact_mod_cast ha
    have hd' : (0:ℝ) ≤ b.dl := by exact_mod_cast hd
    have hc := cos_le_cos_of_nonneg_of_le_pi ht (by linarith [h.angle])
      (show (b.ml:ℝ)+b.wl ≤ m+w by linarith)
    have hq := cos_upper ht
    have hc0 : 0 ≤ cos (m+w) := cos_nonneg_of_mem_Icc ⟨by linarith [h.midpoint,h.width], by linarith [h.angle]⟩
    have hub : d^2 ≤ radiusSq * cosUpper ((b.ml:ℝ)+b.wl)^2 := by
      rw [← clipRadius_sq, ← mul_pow]
      gcongr
      exact h.clipped.trans (mul_le_mul_of_nonneg_left (hc.trans hq) (by linarith))
    have hbad' : (384901/1000000) * cosUpper ((b.ml:ℝ)+b.wl)^2 < (b.dl:ℝ)^2 := by
      unfold cosUpper at hbad ⊢
      simpa using (Rat.cast_lt (K := ℝ)).2 hbad
    nlinarith [pow_le_pow_left₀ hd' hdl 2,
      mul_nonneg (by linarith [hr.2] : 0 ≤ (384901/1000000)-radiusSq) (sq_nonneg (cosUpper ((b.ml:ℝ)+b.wl)))]
  · have hlo : -((111/100):ℝ) ≤ (b.ml:ℝ)-b.wh := by simpa using (Rat.cast_le (K := ℝ)).2 ha
    have hh := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ (b.ml:ℝ)-b.wh)
      (by linarith [h.angle, h.width] : m-w ≤ π/2) (show (b.ml:ℝ)-b.wh ≤ m-w by linarith)
    have hlow := sin_lower ((b.ml:ℝ)-b.wh)
    have hbad' : 2*(3141593/1000000)*(b.dh:ℝ)^2 < 1+sinLower ((b.ml:ℝ)-b.wh) := by
      unfold sinLower sinSeventh at hbad ⊢
      by_cases hp : (0:ℚ) ≤ b.ml - b.wh
      · have hp' : (0:ℝ) ≤ (b.ml:ℝ)-b.wh := by exact_mod_cast hp
        rw [if_pos hp] at hbad; rw [if_pos hp']; simpa using (Rat.cast_lt (K := ℝ)).2 hbad
      · have hp' : ¬ (0:ℝ) ≤ (b.ml:ℝ)-b.wh := by exact_mod_cast hp
        rw [if_neg hp] at hbad; rw [if_neg hp']; simpa using (Rat.cast_lt (K := ℝ)).2 hbad
    have hbd := (div_le_iff₀ (by positivity)).1 h.endpoint
    have hs := pow_le_pow_left₀ hpos hdh 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) pi_pos.le,
      mul_nonneg (by linarith [pi_lt_d6] : 0 ≤ (3141593/1000000)-π) (sq_nonneg (b.dh:ℝ))]

inductive Axis | d | m | w

def Box.left (b : Box) : Axis → ℚ → Box
  | .d, c => {b with dh := c}
  | .m, c => {b with mh := c}
  | .w, c => {b with wh := c}

def Box.right (b : Box) : Axis → ℚ → Box
  | .d, c => {b with dl := c}
  | .m, c => {b with ml := c}
  | .w, c => {b with wl := c}

theorem split_contains (b : Box) (a : Axis) (c : ℚ) {d m w : ℝ} (h : b.Contains d m w) :
    (b.left a c).Contains d m w ∨ (b.right a c).Contains d m w := by
  cases a <;> simp only [Box.left, Box.right, Box.Contains] at * <;> grind

inductive Tree
  | numeric (line : ℕ) (box : Box)
  | excluded
  | localRef
  | split (axis : Axis) (cut : ℚ) (left right : Tree)

def Box.withinLocal (b : Box) : Bool :=
  decide (localBox.dl ≤ b.dl ∧ b.dh ≤ localBox.dh ∧ localBox.ml ≤ b.ml ∧
    b.mh ≤ localBox.mh ∧ localBox.wl ≤ b.wl ∧ b.wh ≤ localBox.wh)

theorem withinLocal_sound (b : Box) (h : b.withinLocal = true) {d m w : ℝ}
    (hb : b.Contains d m w) : localBox.Contains d m w := by
  simp only [Box.withinLocal, decide_eq_true_eq] at h
  rcases h with ⟨a,a',c,c',e,e'⟩
  rcases hb with ⟨l,l',m,m',w,w'⟩
  exact ⟨le_trans (by exact_mod_cast a) l, l'.trans (by exact_mod_cast a'),
    le_trans (by exact_mod_cast c) m, m'.trans (by exact_mod_cast c'),
    le_trans (by exact_mod_cast e) w, w'.trans (by exact_mod_cast e')⟩

def Tree.check : Tree → Box → Bool
  | .numeric _ box, b => decide (box = b)
  | .excluded, b => b.excluded
  | .localRef, b => b.withinLocal
  | .split a c l r, b => l.check (b.left a c) && r.check (b.right a c)

inductive Tree.HasNumeric : Tree → ℕ → Box → Prop
  | here (n b) : HasNumeric (.numeric n b) n b
  | left (h : HasNumeric l n b) : HasNumeric (.split a c l r) n b
  | right (h : HasNumeric r n b) : HasNumeric (.split a c l r) n b

theorem Tree.cover (tree : Tree) (b : Box) (hc : tree.check b = true)
    {d m w : ℝ} (hb : b.Contains d m w) (ha : Admissible d m w) :
    localBox.Contains d m w ∨ ∃ n box, tree.HasNumeric n box ∧ box.Contains d m w := by
  induction tree generalizing b with
  | numeric n box =>
    exact Or.inr ⟨n, box, .here .., (of_decide_eq_true hc : box = b).symm ▸ hb⟩
  | excluded => exact (excluded_sound _ hb hc ha).elim
  | localRef => exact Or.inl (withinLocal_sound _ hc hb)
  | split a c l r ihl ihr =>
    change (_ && _) = true at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hl,hr⟩ := hc
    rcases split_contains b a c hb with hb | hb
    · rcases ihl _ hl hb with h | ⟨n,box,ht,hb'⟩
      · exact Or.inl h
      · exact Or.inr ⟨n,box,.left ht,hb'⟩
    · rcases ihr _ hr hb with h | ⟨n,box,ht,hb'⟩
      · exact Or.inl h
      · exact Or.inr ⟨n,box,.right ht,hb'⟩

end SphericalLogEnergy.Sector
