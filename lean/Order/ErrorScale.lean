import Order.StripPowers
import Order.ProfileRatio

noncomputable section
open Real Set
open scoped Classical
namespace Orient.Swap.Str

variable {r s b β C B w m d z e : ℝ}

private lemma normalize_error (hb : 0 < b) (ht : 0 < β) (hs : 1 ≤ s)
    (big : 8 ≤ r) (hB : 1 ≤ B) (budget : 1024*B*C ≤ b*r)
    (hz : z ≤ 2*(C*√β*r)) (error : e ≤ 16*(|d| * z)/(b*√β*√s)) :
    e ≤ |d| * r^2 / (32*B*√s) := by
  have hp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  have rp : 0 < r := by linarith
  refine error.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (abs_nonneg d))
      (by norm_num : (0:ℝ) ≤ 16)) (by positivity)).trans ?_)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right budget (abs_nonneg d)]

lemma end_error (hb : 0 < b) (ht : 0 < β) (hs : 1 ≤ s)
    (big : 8 ≤ r) (hB : 1 ≤ B) (budget : 1024*B*C ≤ b*r)
    (hz : z ≤ 2*(C*√β*r)) (error : e ≤ 16*(|d| * z)/(b*√β*√s))
    {a : ℝ} (delta : |d| ≤ 2*a) (price : a*r^144 ≤ 1) :
    e ≤ 1/(r^8)^15 := by
  have rp : 1 ≤ r := by linarith
  have pos := zero_lt_one.trans_le rp
  have b' := zero_lt_one.trans_le hB
  have sq := one_le_sqrt.mpr hs
  have sp := zero_lt_one.trans_le sq
  refine (normalize_error hb ht hs big hB budget hz error).trans ?_
  rw [← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,← pow_add]
  have a' := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ rp (show 2+8*15 ≤ 144 by decide)) (abs_nonneg d)
  have p := mul_le_mul_of_nonneg_right delta (pow_nonneg pos.le 144)
  linarith only [a',p,price,one_le_mul_of_one_le_of_one_le hB sq]

lemma inner_error (hb : 0 < b) (ht : 0 < β) (hs : 1 ≤ s) (size : s ≤ r^6)
    (big : 8 ≤ r) (hB : 1 ≤ B) (budget : 1024*B*C ≤ b*r)
    (hz : z ≤ 2*(C*√β*r)) (error : e ≤ 16*(|d| * z)/(b*√β*√s))
    (hw : 0 < w) (hm : 0 < m) (delta : |d| * (r^7/w) ≤ B*m*(4*s/w)) :
    e < m*(1/r/4) := by
  have rp : 0 < r := by linarith
  have bp := zero_lt_one.trans_le hB
  have sp := zero_lt_one.trans_le hs
  have sq : √s ≤ r^3 := sqrt_le_iff.mpr ⟨by positivity,by rwa [← pow_mul]⟩
  have reduced : |d| * r^7 ≤ 4*B*m*s := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hw] at delta
    linarith only [delta]
  have le : |d| * r^7 ≤ 4*B*m*(√s*r^3) := by
    refine reduced.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (sq_sqrt sp.le).symm.le.trans
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_left sq (sqrt_nonneg s))
  refine lt_of_le_of_lt (normalize_error hb ht hs big hB budget hz error) ?_
  refine lt_of_le_of_lt (b := m/(8*r^2)) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos rp 3)
    linarith only [le]
  have t : 4*r < 8*r^2 := by nlinarith
  rw [show m*(1/r/4) = m/(4*r) by ring]
  exact div_lt_div_of_pos_left hm (by positivity) t

lemma clearance_low {R : ℕ} (h : 1 ≤ (R:ℝ)) :
    1/(R:ℝ) ≤ 1/root8 R ∧ 1/root8 R ≤ clearance R := by
  have pos := zero_lt_one.trans_le h
  unfold root8 clearance
  refine ⟨one_div_le_one_div_of_le (by positivity) ((Real.rpow_le_rpow_of_exponent_le h
    (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq (rpow_one _)),?_⟩
  rw [one_div,← Real.rpow_neg pos.le]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

end Orient.Swap.Str
