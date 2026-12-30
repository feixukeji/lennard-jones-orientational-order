import Orient.Swap.Str.Profile

noncomputable section
open Real Set
namespace Orient.Swap.Str

def part (t : ℝ) := (1+sigma t)/2

lemma part_open {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : part t ∈ Ioo (0:ℝ) 1 := by
  have bound : |sigma t| < 1 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [sigma_unit t,pow_pos (chi_pos ht) 2]
  obtain ⟨lo,hi⟩ := abs_lt.mp bound
  unfold part
  constructor <;> linarith

private lemma profile_denom {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1/2:ℝ)^192 ≤ denom t ∧ denom t ≤ 2 := by
  have h := sub_nonneg.mpr ht.2
  unfold denom
  constructor
  · rcases le_total (1/2) t with e|e
    · exact (pow_le_pow_left₀ (by norm_num) e _).trans (le_add_of_nonneg_left (pow_nonneg h _))
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : 1/2 ≤ 1-t) _).trans
      (le_add_of_nonneg_right (pow_nonneg ht.1 _))
  exact (add_le_add (pow_le_one₀ h (sub_le_self _ ht.1)) (pow_le_one₀ ht.1 ht.2)).trans_eq
    (by norm_num)

private lemma profile_chi {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (t*(1-t))^96 ≤ chi t := by
  have nn := pow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) 96
  have h : (t*(1-t))^96 ≤ 2*(t*(1-t))^96/denom t :=
    (le_div_iff₀' (denom_pos t)).mpr (mul_le_mul_of_nonneg_right (profile_denom ht).2 nn)
  rw [chi,mul_comm ((1-t)^96),← mul_pow]
  exact h.trans (le_mul_of_one_le_right (nn.trans h)
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))))

private lemma theta_sub (u t : ℝ) :
    theta u-theta t = 2*((t*(1-u))^192-(u*(1-t))^192)/(denom u*denom t) := by
  rw [theta,theta,div_sub_div _ _ (denom_pos u).ne' (denom_pos t).ne',mul_pow,mul_pow]
  congr 1
  unfold denom
  generalize (1-u)^192 = a
  generalize (1-t)^192 = b
  generalize u^192 = c
  generalize t^192 = d
  ring

private lemma part_diff_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 2*|u-t| ≤ min t (1-t) →
      |part u-part t| ≤ C*(t*(1-t))^191*|u-t| := by
  let D := (1/2:ℝ)^192
  have dp : 0 < D := by unfold D; positivity
  refine ⟨2*192*2^191/(D*D),by positivity,fun t ht u hu near => ?_⟩
  have h := sub_nonneg.mpr ht.2
  have g := sub_nonneg.mpr hu.2
  have left : 1-u ≤ 2*(1-t) := by
    linarith only [near.trans (min_le_right _ _),neg_le_abs (u-t),h]
  have right : u ≤ 2*t := by
    linarith only [near.trans (min_le_left _ _),le_abs_self (u-t),ht.1]
  have cap : max |t*(1-u)| |u*(1-t)| ≤ 2*(t*(1-t)) := by
    rw [abs_of_nonneg (mul_nonneg ht.1 g),abs_of_nonneg (mul_nonneg hu.1 h)]
    exact max_le ((mul_le_mul_of_nonneg_left left ht.1).trans_eq (mul_left_comm ..))
      ((mul_le_mul_of_nonneg_right right h).trans_eq (mul_assoc ..))
  have num := abs_pow_sub_pow_le (t*(1-u)) (u*(1-t)) 192
  rw [show t*(1-u)-u*(1-t) = t-u by ring,abs_sub_comm t u] at num
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at num
  have power := num.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) cap 191) (by positivity))
  have den : D*D ≤ denom u*denom t :=
    mul_le_mul (profile_denom hu).1 (profile_denom ht).1 dp.le (denom_pos u).le
  have step : |part u-part t| ≤ |theta u-theta t| := by
    rw [part,part,← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
    linarith only [sigma_diff u t]
  refine step.trans ?_
  rw [theta_sub,abs_div,abs_of_pos (mul_pos (denom_pos u) (denom_pos t)),abs_mul,
    abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _))
    (mul_pos dp dp) den).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left power (by norm_num : (0:ℝ) ≤ 2))
      (mul_pos dp dp).le).trans_eq ?_)
  rw [mul_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  ac_rfl

theorem profile_ratio : ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
    2*|u-t| ≤ min t (1-t) →
      |part u-part t| * min t (1-t) ≤ B * min (part t) (1-part t) * |u-t| ∧
      |part u-part t|^2 ≤ B * (part t*(1-part t)) * chi u * |u-t|^2 := by
  obtain ⟨C,hC,diff⟩ := part_diff_bound
  let B := max 1 (max (8*C) (C^2*4*4^96))
  have first : 8*C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have second : C^2*4*4^96 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,le_max_left _ _,fun t ht u hu near => ?_⟩
  let a := t*(1-t)
  let b := u*(1-u)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have h := sub_pos.mpr ht.2
  have ha : 0 ≤ a := mul_nonneg ht.1.le h.le
  have hb : 0 ≤ b := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have one : a ≤ 1 := (mul_le_of_le_one_left h.le ht.2.le).trans (sub_le_self _ ht.1.le)
  have span : min t (1-t) ≤ 2*a := by
    unfold a
    rcases le_total t (1-t) with e|e
    · exact (min_le_left _ _).trans (by linarith only [mul_le_mul_of_nonneg_left e ht.1.le])
    exact (min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonneg_left e h.le])
  have compare : a ≤ 4*b := by
    have l : t ≤ 2*u := by linarith only [near.trans (min_le_left _ _),neg_le_abs (u-t)]
    have r : 1-t ≤ 2*(1-u) := by linarith only [near.trans (min_le_right _ _),le_abs_self (u-t)]
    exact (mul_le_mul l r h.le (by linarith only [hu.1])).trans_eq (by unfold b; ring)
  have pin : a^192 ≤ 4*(part t*(1-part t)) := by
    have sq := pow_le_pow_left₀ (pow_nonneg ha 96) (profile_chi ht') 2
    rw [← pow_mul] at sq
    refine sq.trans_eq ?_
    unfold part
    linarith only [sigma_unit t]
  have other : a^96 ≤ 4^96*chi u := by
    refine (pow_le_pow_left₀ ha compare 96).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (profile_chi hu) (by positivity)
  have hp := part_open ht
  have rest := sub_nonneg.mpr hp.2.le
  have delta : |part u-part t| ≤ C*a^191*|u-t| := diff t ht' u hu near
  constructor
  · have m : part t*(1-part t) ≤ min (part t) (1-part t) :=
      le_min (mul_le_of_le_one_right hp.1.le (sub_le_self _ hp.1.le))
        (mul_le_of_le_one_left rest hp.2.le)
    calc
      _ ≤ C*a^191*|u-t| * (2*a) :=
        mul_le_mul delta span (le_min ht.1.le h.le) ((abs_nonneg _).trans delta)
      _ = 2*C*a^192*|u-t| := by rw [pow_succ a 191]; ac_rfl
      _ ≤ 2*C*(4*min (part t) (1-part t))*|u-t| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pin.trans (mul_le_mul_of_nonneg_left m (by norm_num))) (by positivity)) (abs_nonneg _)
      _ = 8*C*min (part t) (1-part t)*|u-t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right first (le_min hp.1.le rest)) (abs_nonneg _)
  have power : a^382 ≤ a^192*a^96 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one ha one (by decide)
  have prod := power.trans (mul_le_mul pin other (pow_nonneg ha _) ((pow_nonneg ha _).trans pin))
  have nn : 0 ≤ chi u := (pow_nonneg hb 96).trans (profile_chi hu)
  calc
    _ ≤ (C*a^191*|u-t|)^2 := pow_le_pow_left₀ (abs_nonneg _) delta 2
    _ = C^2*a^382*|u-t|^2 := by rw [mul_pow,mul_pow,← pow_mul]
    _ ≤ C^2*(4*(part t*(1-part t))*(4^96*chi u))*|u-t|^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prod (sq_nonneg _)) (sq_nonneg _)
    _ = C^2*4*4^96*(part t*(1-part t))*chi u*|u-t|^2 := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right second (mul_nonneg hp.1.le rest)) nn) (sq_nonneg _)

end Orient.Swap.Str
