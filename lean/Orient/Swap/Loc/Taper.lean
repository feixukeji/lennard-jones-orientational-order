import Orient.Swap.Loc.Middle
import Orient.Swap.Loc.Range

/-! The eighth-power transition of §6. Use the larger of the local depth
and R^(-1/8) as the scale of oscillation at an endpoint. -/
noncomputable section
open LJ Set Filter Orient.Concrete
namespace Orient.Swap

def depth (R : ℕ) (v : Lattice) := max 0 (min 1 (4-(rad v:ℝ)/R))
def taper (R : ℕ) (v : Lattice) := 1-depth R v^8
def fillPatch (R : ℕ) (T X : Patch) : Patch :=
  fun v => T v + taper R v • (X v-T v)

variable {R s : ℕ} {v u : Lattice} {a : Params} {j k : ℕ}

lemma depth_bounds (R : ℕ) (v : Lattice) : depth R v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma taper_zero (hr : 0 < R) (h : rad v ≤ 3*R) : taper R v = 0 := by
  have e : (rad v:ℝ)/R ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  simp [taper,depth,min_eq_left (by linarith : 1 ≤ 4-(rad v:ℝ)/R)]

lemma taper_one (hr : 0 < R) (h : 4*R ≤ rad v) : taper R v = 1 := by
  have e : (4:ℝ) ≤ (rad v:ℝ)/R := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h)
  have t : min 1 (4-(rad v:ℝ)/R) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp [taper,depth,max_eq_left t]

lemma depth_move (v : Lattice) (hu : hex u ≤ 4*s) :
    |depth R (v+u)-depth R v| ≤ 4*(s:ℝ)/R := by
  have h : rad u ≤ 4*s := (le_max_left _ _).trans hu
  have e : |(rad (v+u):ℝ)-rad v| ≤ 4*s := by
    have a : rad (v+u) ≤ rad v + 4*s := by simp [rad] at *; omega
    have b : rad v ≤ rad (v+u) + 4*s := by simp [rad] at *; omega
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast a),
      sub_le_iff_le_add'.mpr (by exact_mod_cast b)⟩
  unfold depth
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp; positivity)
    ((abs_min_sub_min_le_max ..).trans (max_le (by simp; positivity) ?_)))
  rw [sub_sub_sub_cancel_left,abs_sub_comm,← sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R)]
  exact div_le_div_of_nonneg_right e (by positivity)

def root8 (R : ℕ) := (R:ℝ)^(1/8:ℝ)

lemma root8_pow (R : ℕ) : (root8 R)^8 = R := by
  rw [root8,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma root8_large (rs : RefillScale a) (n : Numeric a) : 4 ≤ root8 (a.R j) := by
  have h : (4:ℝ)^8 ≤ a.R j := (by norm_num : (4:ℝ)^8 ≤ 10^10).trans
    (rs.large.trans (radius_ge n j))
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by unfold root8; positivity)
    (h.trans_eq (root8_pow _).symm)

lemma scale_root8 (rs : RefillScale a) (n : Numeric a) (hk : k ≤ a.topBit j) :
    ((2^k:ℕ):ℝ) ≤ root8 (a.R j)^6 := by
  have hr := rs.one n j
  have e : 1 ≤ ⌊(a.R j:ℝ)^(3/4:ℝ)⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hr (by norm_num))
  refine (Nat.cast_le.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
      (Nat.pow_log_le_self _ (by omega : ⌊(a.R j:ℝ)^(3/4:ℝ)⌋₊ ≠ 0)))).trans
        ((Nat.floor_le (by positivity)).trans_eq ?_)
  rw [root8,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma taper_move (big : 4 ≤ root8 R) (hs : (s:ℝ) ≤ root8 R^6) (v : Lattice)
    (hu : hex u ≤ 4*s) :
    |taper R (v+u)-taper R v| ≤ 4096*(s:ℝ)/R * (root8 R*(depth R v^8 + 1/R)) := by
  let r := root8 R
  let M := max (depth R v) (1/r)
  have rp : 0 < r := by unfold r; linarith
  have pow : r^8 = R := root8_pow _
  have hR : 0 < (R:ℝ) := pow ▸ pow_pos rp _
  have m : 1/r ≤ M := le_max_right _ _
  have mp := (by positivity : 0 < 1/r).trans_le m
  have d : depth R v ≤ M := le_max_left _ _
  have e := depth_move (R := R) v hu
  have tiny : 4*(s:ℝ)/R ≤ 1/r := by
    rw [div_le_div_iff₀ hR rp,one_mul,← pow]
    calc
      _ ≤ r*r^6*r := by gcongr
      _ = _ := by ring
  have b : max |depth R (v+u)| |depth R v| ≤ 2*M := by
    rw [abs_of_nonneg (depth_bounds ..).1,abs_of_nonneg (depth_bounds ..).1]
    exact max_le (by linarith [(abs_le.mp e).2]) (by linarith)
  have h₈ : M^8 ≤ depth R v^8 + 1/R := by
    unfold M
    rcases le_total (depth R v) (1/r) with h|h
    · rw [max_eq_right h,div_pow,one_pow,pow]
      exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  have h₇ : M^7 ≤ r*(depth R v^8+1/R) := by
    have w := (div_le_iff₀ rp).mp m
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₈ rp.le)
    linarith [mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ M^7)]
  rw [taper,taper,sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_pow_sub_pow_le _ _ 8).trans ?_
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  calc
    _ ≤ 4*(s:ℝ)/R * 8 * (2*M)^7 := by gcongr
    _ = 4096*(s:ℝ)/R*M^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₇ (by positivity)

def TaperScale (a : Params) := (640000 / a.b)^8 ≤ a.β

lemma taper_scale (w : Window) : ∀ᶠ a in table w, TaperScale a := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => .of_forall fun x => ?_
  filter_upwards [eventually_ge_atTop ((640000/(x 9)⁻¹)^8)] with β h
  exact fun _ _ => h

end Orient.Swap
