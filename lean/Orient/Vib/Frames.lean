import Orient.Rigid.ComplexPlane

/-! Appendix C, expanding a transported path. Angles are summed with
their signs; the remainder estimate also covers paths winding many times. -/
noncomputable section
open LJ LJ.Local Orient.Rigid Finset
namespace Orient.Vib

private lemma complex_turn (t : ℝ) :
    ‖Complex.exp (t*Complex.I)-1‖ ≤ 2*|t| ∧
    ‖Complex.exp (t*Complex.I)-1-t*Complex.I‖ ≤ 3*|t|^2 := by
  have e : ‖(t:ℂ)*Complex.I‖ = |t| := by simp
  by_cases h : |t| ≤ 1
  · have u := e.trans_le h
    rw [← e]
    exact ⟨Complex.norm_exp_sub_one_le u,
      (Complex.norm_exp_sub_one_sub_id_le u).trans (le_mul_of_one_le_left
        (sq_nonneg _) (by norm_num))⟩
  have a := norm_sub_le (Complex.exp (t*Complex.I)) 1
  rw [Complex.norm_exp_ofReal_mul_I,norm_one] at a
  have b := norm_sub_le (Complex.exp (t*Complex.I)-1) (t*Complex.I)
  rw [e] at b
  constructor <;> nlinarith

private lemma Z_J (x : Plane) : Z (rotJ x) = Complex.I*Z x := by
  apply Complex.ext <;> simp [Z_apply,rotJ]

lemma turn_bound (t : ℝ) (x : Plane) : ‖rotP t x-x‖ ≤ 2*|t| * ‖x‖ := by
  rw [← Z.norm_map (rotP t x-x),map_sub,Z_rot,circleMap,Complex.ofReal_one,
    one_mul,zero_add,← sub_one_mul,norm_mul,Z.norm_map]
  exact mul_le_mul_of_nonneg_right (complex_turn t).1 (norm_nonneg _)

lemma turn_error (t : ℝ) (x : Plane) :
    ‖rotP t x-x-t • rotJ x‖ ≤ 3*|t|^2*‖x‖ := by
  rw [← Z.norm_map (rotP t x-x-t • rotJ x),map_sub,map_sub,map_smul,Z_J,Z_rot,
    circleMap,Complex.ofReal_one,one_mul,zero_add,← sub_one_mul,Complex.real_smul,
    ← mul_assoc,← sub_mul,norm_mul,Z.norm_map]
  exact mul_le_mul_of_nonneg_right (complex_turn t).2 (norm_nonneg _)

lemma step_error (t : ℝ) (d u : Plane) (hd : ‖d‖ = 1) :
    ‖(rotP t (d+u)-d)-(u+t • rotJ d)‖ ≤ 3*|t|^2+2*|t| * ‖u‖ := by
  rw [map_add,show rotP t d+rotP t u-d-(u+t • rotJ d) =
    (rotP t d-d-t • rotJ d)+(rotP t u-u) by abel]
  have a := turn_error t d
  rw [hd,mul_one] at a
  exact (norm_add_le _ _).trans (add_le_add a (turn_bound t u))

def pathCost (u : ℕ → Plane) (ω : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (‖u j‖+|ω j|)

def cumulative (ω : ℕ → ℝ) (j : ℕ) := ∑ p ∈ range j, ω p

/-- `u j` is the error of the step in its own frame, in spacing units. -/
theorem path_error (n : ℕ) (d u : ℕ → Plane) (ω : ℕ → ℝ)
    (h : ∀ j < n, ‖d j‖ = 1) :
    ‖(∑ j ∈ range n, (rotP (cumulative ω j) (d j + u j)-d j)) -
      ∑ j ∈ range n, (u j + cumulative ω j • rotJ (d j))‖ ≤
      n * (5 * pathCost u ω n ^ 2) := by
  rw [← sum_sub_distrib]
  have p : 0 ≤ pathCost u ω n := by unfold pathCost; positivity
  refine (norm_sum_le _ _).trans ?_
  suffices w : ∀ j ∈ range n, ‖(rotP (cumulative ω j) (d j+u j)-d j)-
      (u j+cumulative ω j • rotJ (d j))‖ ≤ 5*pathCost u ω n ^ 2 by
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum w
  intro j hj
  have a := mem_range.mp hj
  have b : |cumulative ω j| ≤ pathCost u ω n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (range_mono a.le)
      (fun i _ _ => abs_nonneg (ω i))).trans ?_
    exact sum_le_sum fun i _ => le_add_of_nonneg_left (norm_nonneg _)
  have c : ‖u j‖ ≤ pathCost u ω n :=
    (le_add_of_nonneg_right (abs_nonneg (ω j))).trans
      (single_le_sum (f := fun i => ‖u i‖+|ω i|) (fun i _ => by positivity) hj)
  refine (step_error _ _ _ (h _ a)).trans ?_
  linarith [pow_le_pow_left₀ (abs_nonneg _) b 2,mul_le_mul b c (norm_nonneg _) p]

lemma path_cost_sq (n : ℕ) (u : ℕ → Plane) (ω : ℕ → ℝ) :
    pathCost u ω n ^ 2 ≤ n * ∑ j ∈ range n, 2*(‖u j‖^2+(ω j)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun j => ‖u j‖+|ω j|)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _))
  linarith [sq_nonneg (‖u j‖-|ω j|),sq_abs (ω j)]

end Orient.Vib
