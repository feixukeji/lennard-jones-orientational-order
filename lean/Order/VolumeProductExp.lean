import Order.VolumeProductDefs

/-! For a deletion, differentiate the difference of the two exponentials
along the same interpolation parameter. This keeps the coefficient of
the signed exponent difference positive. -/
noncomputable section
open LJ Set Filter Topology
namespace Orient.Evo.Volume.Product
open Real

variable {a b c m h g W W' D L s : ℝ}

private def segmentValue (a₀ a₁ t : ℝ) := a₀ + t * (a₁-a₀)

private lemma segment_deriv (a₀ a₁ t : ℝ) :
    HasDerivAt (fun u => exp (segmentValue a₀ a₁ u))
      (exp (segmentValue a₀ a₁ t) * (a₁-a₀)) t := by
  have d := ((hasDerivAt_id' t).mul_const (a₁-a₀)).const_add a₀
  rw [one_mul] at d
  exact d.exp

private lemma segment_bound {a₀ a₁ t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₀ : |c| * exp a₀ ≤ W) (h₁ : |c| * exp a₁ ≤ W) :
    |c| * exp (segmentValue a₀ a₁ t) ≤ W := by
  rcases le_total a₀ a₁ with e|e
  · refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg c)) h₁
    unfold segmentValue
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr e) ht.2]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg c)) h₀
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr e))

private lemma segment_gap {a₀ a₁ b₀ b₁ t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₀ : |a₀-b₀| ≤ D) (h₁ : |a₁-b₁| ≤ D) :
    |segmentValue a₀ a₁ t - segmentValue b₀ b₁ t| ≤ D := by
  have u := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2)
  have v := mul_le_mul_of_nonneg_left h₁ ht.1
  rw [show segmentValue a₀ a₁ t - segmentValue b₀ b₁ t =
      (1-t)*(a₀-b₀) + t*(a₁-b₁) by unfold segmentValue; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  linarith only [u,v]

lemma interpolate {a₀ a₁ b₀ b₁ : ℝ}
    (h₀ : |a₀-b₀| ≤ D) (h₁ : |a₁-b₁| ≤ D)
    (l₀ : |c| * exp a₀ ≤ W) (l₁ : |c| * exp a₁ ≤ W)
    (r₀ : |c| * exp b₀ ≤ W') (r₁ : |c| * exp b₁ ≤ W') :
    ∃ a b, |a-b| ≤ D ∧ |c| * exp a ≤ W ∧ |c| * exp b ≤ W' ∧
      (exp a₁-exp a₀) - (exp b₁-exp b₀) = exp a*(a₁-a₀) - exp b*(b₁-b₀) := by
  let F := fun t => exp (segmentValue a₀ a₁ t) - exp (segmentValue b₀ b₁ t)
  let d := fun t => exp (segmentValue a₀ a₁ t)*(a₁-a₀) - exp (segmentValue b₀ b₁ t)*(b₁-b₀)
  have der (t : ℝ) : HasDerivAt F (d t) t :=
    (segment_deriv _ _ _).sub (segment_deriv _ _ _)
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope F d zero_lt_one
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
  have mem := Ioo_subset_Icc_self ht
  refine ⟨_, _, segment_gap mem h₀ h₁, segment_bound mem l₀ l₁, segment_bound mem r₀ r₁, ?_⟩
  change _ = d t
  rw [e, sub_zero, div_one]
  simp only [F, segmentValue, one_mul, add_sub_cancel, zero_mul, add_zero]
  ring

private lemma exp_gap (a b : ℝ) : |exp a-exp b| ≤ (exp a+exp b)*|a-b| := by
  have one (x y : ℝ) : exp x-exp y ≤ exp x*|x-y| := by
    have u := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add, add_sub_cancel] at u
    exact (show exp x-exp y ≤ exp x*(x-y) by linarith only [u]).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
  have v := one b a
  rw [abs_sub_comm b a] at v
  have u := one a b
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith [mul_nonneg (exp_pos a).le (abs_nonneg (a-b))],
    u.trans (le_add_of_nonneg_right (by positivity))⟩

lemma change_bound (hs : |s| = 1) (close : |a-b| ≤ D)
    (left : |c| * exp a ≤ W) (right : |c| * exp b ≤ W') :
    s * (c*exp a - c*exp b) ≤ (W+W')*D := by
  refine (Flow.sign_le hs).trans ?_
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (exp_gap a b) (abs_nonneg _)).trans ?_
  rw [← mul_assoc, mul_add]
  exact mul_le_mul (add_le_add left right) close (abs_nonneg _)
    ((by positivity : 0 ≤ |c| * exp a + |c| * exp b).trans (add_le_add left right))

lemma product_bound (hs : |s| = 1) (positive : 0 < c) (close : |a-b| ≤ D)
    (left : |c| * exp a ≤ W) (right : |c| * exp b ≤ W')
    (dl : |m| * exp a ≤ W) (dr : |m| * exp b ≤ W')
    (nn : 0 ≤ L) (lead : s*(h-g) ≤ L) (error : D*|g| ≤ 6*L)
    (extra : D ≤ 6*L ∨ m = 0) :
    s * ((m*exp a + c*exp a*h) - (m*exp b + c*exp b*g)) ≤ 32*(W+W')*L := by
  have wn : 0 ≤ W := (by positivity : 0 ≤ |c| * exp a).trans left
  have wn' : 0 ≤ W' := (by positivity : 0 ≤ |c| * exp b).trans right
  have sum := add_nonneg wn wn'
  have v : s * (m*exp a - m*exp b) ≤ (W+W')*(6*L) := by
    rcases extra with small | rfl
    · exact (change_bound hs close dl dr).trans (mul_le_mul_of_nonneg_left small sum)
    simp only [zero_mul, sub_zero, mul_zero]
    positivity
  have u : s*((c*exp a - c*exp b)*g) ≤ (W+W')*(6*L) := by
    refine (Flow.sign_le hs).trans ?_
    rw [abs_mul]
    have e := Flow.signs fun z hz => change_bound hz close left right
    exact (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left error sum)
  have w : c*exp a * (s*(h-g)) ≤ (W+W')*L := by
    rw [abs_of_pos positive] at left
    exact (mul_le_mul_of_nonneg_left lead (by positivity : 0 ≤ c*exp a)).trans
      (mul_le_mul_of_nonneg_right (left.trans (le_add_of_nonneg_right wn')) nn)
  calc
    _ = s * (m*exp a - m*exp b) + s*((c*exp a - c*exp b)*g) + c*exp a * (s*(h-g)) := by ring
    _ ≤ _ := add_le_add (add_le_add v u) w
    _ ≤ _ := by linarith only [mul_nonneg sum nn]

end Orient.Evo.Volume.Product
