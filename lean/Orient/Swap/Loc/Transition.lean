import Orient.Swap.Loc.Taper
import Orient.Swap.Loc.Affine

/-! Quantitative wall room after the refill transition and independent
perturbations. The estimates here are for the supplied lattice chart. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {j k : ℕ} {v : Lattice} {X T Y : Patch}

lemma old_wall (hr : 0 < (a.R j:ℝ)) (reg : regularity a j X T ≠ 0)
    (lo : 2*a.R j ≤ rad v) (hi : 4*rad v ≤ 23*a.R j)
    (hk : k ≤ a.topBit j) (x : ℝ) (hx : x ∈ lengths X v k) :
    Real.sqrt (2^k)*x/a.b ≤ 1-1/a.R j := by
  have g := right_ne_zero_of_mul (left_ne_zero_of_mul reg)
  have mem : v ∈ (patch (a.R j) true).filter
      (fun w => 2*a.R j ≤ rad w ∧ 4*rad w ≤ 23*a.R j) :=
    Finset.mem_filter.mpr ⟨in_patch (by omega) (by omega),lo,hi⟩
  have h := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp g v mem) k
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  by_contra! e
  apply h
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨x,hx,step_zero ?_⟩
  have b := (lt_div_iff₀ hr).mp (show 1-Real.sqrt (2^k)*x/a.b < 1/a.R j by linarith)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

def slack (R : ℕ) (v : Lattice) := depth R v^8 + 1/R
def osc (R s : ℕ) (v : Lattice) := root8 R^2 * ((s:ℝ)/R) * slack R v

lemma osc_lower {s R : ℕ} (hr : 4 ≤ root8 R) (hs : 0 < s) (w : Lattice) :
    1/(R:ℝ)^2 ≤ osc R s w := by
  have e : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h : 1 ≤ root8 R^2 := by nlinarith
  rw [osc,slack]
  calc
    _ = 1*((1:ℝ)/R)*(1/R) := by rw [one_mul,← pow_two,div_pow,one_pow]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

lemma transition_error (rs : RefillScale a) (n : Numeric a) (ts : TestScale a)
    (reg : regularity a j X T ≠ 0) (hi : 4*rad v ≤ 21*a.R j)
    (hk : k ≤ a.topBit j)
    (pert : ∀ w, rad w ≤ 5*a.R j+a.R j/2 →
      ‖Y w - fillPatch (a.R j) T X w‖ ≤ 1/(a.R j:ℝ)^2)
    {u : Lattice} (hu : hex u ≤ 4*2^k) :
    ‖Y (v+u) - (T (v+u)+taper (a.R j) v • (X (v+u)-T (v+u)))‖ ≤
      10000*osc (a.R j) (2^k) v := by
  have big := root8_large (j := j) rs n
  have os := osc_lower big (pow_pos (by decide : 0 < 2) k) v
  have nn := (show 0 ≤ 1/(a.R j:ℝ)^2 by positivity).trans os
  have sz := test_size rs n hk
  have le := (le_max_left (rad u) _).trans hu
  have ub : rad (v+u) ≤ 5*a.R j+a.R j/2 := by simp [rad] at le hi ⊢; omega
  have pp := pert (v+u) ub
  by_cases low : 2*a.R j ≤ rad v
  · have lb : 3*a.R j ≤ 4*rad (v+u) := by simp [rad] at le low ⊢; omega
    have mem := in_extended (in_patch lb (by omega))
    have z := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul reg))) _ mem
    have rp := zero_lt_one.trans_le (rs.one n j)
    have cp := ts.small.1
    have r : 0 < root8 (a.R j) := by linarith
    have d : ‖X (v+u)-T (v+u)‖ ≤ 2*root8 (a.R j) := (cap_support (by positivity) z).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left r.le ts.small.2) (by norm_num))
    have b := taper_move big (scale_root8 rs n hk) v hu
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fillPatch (a.R j) T X (v+u)) _).trans ?_
    rw [fillPatch,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
    have b' := mul_le_mul b d (norm_nonneg _) ((abs_nonneg _).trans b)
    have price : |taper (a.R j) (v+u)-taper (a.R j) v| * ‖X (v+u)-T (v+u)‖ ≤
        8192*osc (a.R j) (2^k) v := b'.trans_eq (by unfold osc slack; ring)
    unfold fillPatch at pp
    linarith
  have hr : 0 < a.R j := by omega
  have b : rad (v+u) ≤ 3*a.R j := by simp [rad] at le low ⊢; omega
  rw [fillPatch,taper_zero hr b] at pp
  rw [taper_zero hr (by omega : rad v ≤ 3*a.R j)]
  linarith

lemma normalized_osc (rs : RefillScale a) (n : Numeric a) (ts : TaperScale a)
    (hb : 0 < a.b) (hk : k ≤ a.topBit j) (w : Lattice) :
    Real.sqrt (2^k) * (16*(10000*osc (a.R j) (2^k) w)/((2^k:ℕ):ℝ)) / a.b ≤
      slack (a.R j) w / 4 := by
  let r := root8 (a.R j)
  have h : 4 ≤ r := root8_large rs n
  have rp : 0 < r := by linarith
  have le : 640000/a.b ≤ r := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) rp.le
    ((show (640000 / a.b)^8 ≤ a.β from ts).trans ((radius_ge n j).trans_eq (root8_pow _).symm))
  have b : 640000 ≤ r^3*a.b :=
    ((div_le_iff₀ hb).mp le).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0)) hb.le)
  have e : Real.sqrt (2^k) ≤ r^3 := by
    apply Real.sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,by simpa [r] using scale_root8 rs n hk⟩
  have g : 0 ≤ slack (a.R j) w := by unfold slack; positivity
  unfold osc
  rw [← show r^8 = a.R j from root8_pow _,show root8 (a.R j) = r from rfl]
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 640000)) g,
    mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg rp.le 3) g)]

end Orient.Swap
