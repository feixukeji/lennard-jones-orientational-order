import Order.Trees

/-! Counting separated labels in a disc, and the cost of a scalar
perturbation of the external field at the two ends of a grid step. -/
noncomputable section
open MeasureTheory LJ Finset
open scoped Classical ENNReal
namespace Orient.Thin.Cluster

variable {k : ℕ} {η R : ℝ} {p : Period} {z : Plane} {x : Args k}

lemma disc_size (he : 0 < η) (hs : η ≤ 1) (hp : 4 < p.L) (hr : 4*R < p.L)
    (hx : ∀ i, x i ∈ Metric.ball z R) (sep : x ∈ sectorSet η p k) :
    (k:ℝ) ≤ ((η/2)^2)⁻¹ * p.L^2 := by
  let U := fun i => Metric.ball (x i) (η/2)
  have d : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint U := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun u hi hj => ?_
    have h := sep i j hij
    rw [flat_ball hr (hx i) (hx j),← dist_eq_norm] at h
    linarith [Metric.mem_ball.mp hi,Metric.mem_ball.mp hj,dist_triangle_left (x i) (x j) u]
  have sub : (⋃ i ∈ univ, U i) ⊆ Metric.ball z p.L := by
    intro u hu
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hu
    apply Metric.mem_ball.mpr
    linarith [Metric.mem_ball.mp hi,Metric.mem_ball.mp (hx i),dist_triangle u (x i) z]
  have h := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset d (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at h
  have eq (a : Plane) {r : ℝ} (hr : 0 ≤ r) :
      volume.real (Metric.ball a r) = r^2 * volume.real (Metric.ball (0:Plane) 1) := by
    rw [measureReal_def,Measure.addHaar_ball _ _ hr,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [Plane,measureReal_def]
  have pos : 0 < volume.real (Metric.ball (0:Plane) 1) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne
  simp only [U,eq _ (half_pos he).le,eq z p.pos.le,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc] at h
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right h pos

lemma disc_area (hp : 4 < p.L) : 1+(volume p.domain).toReal ≤ 2*p.L^2 := by
  have h := volume_le_area p
  rw [Period.area] at h
  have l : Real.sqrt 3 / 2 ≤ 1 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg p.L)]

lemma in_disc {a b : Plane} (hr : 4*R < p.L)
    (ha : a ∈ Metric.ball z R) (hb : b ∈ Metric.ball z R) : ‖a-b‖ ≤ p.L/2 := by
  rw [← dist_eq_norm]
  linarith [dist_triangle_right a b z,Metric.mem_ball.mp ha,Metric.mem_ball.mp hb]

lemma disc_room (hr : 4*R < p.L) (he : ∀ i j, i ≠ j → η < ‖x i-x j‖)
    (hx : ∀ i, x i ∈ Metric.ball z R) : x ∈ sectorSet η p k := by
  intro i j hij
  rw [flat_ball hr (hx i) (hx j)]
  exact he _ _ hij

lemma step_length (q : Step k) : ‖shift q‖ ≤ |divisor q| := by
  rcases q with ⟨⟨i,_|j⟩,t⟩
  · simp [shift,divisor]
  simp only [shift,divisor,reduceCtorEq,ite_false,norm_smul,Real.norm_eq_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  by_cases e : a = i
  · simp [dir,e]
  simp [dir,e]

lemma exp_contract {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a-b| := by
  have aux (a b : ℝ) (ha : a ≤ 0) (h : b ≤ a) : Real.exp a - Real.exp b ≤ a-b := by
    have e : Real.exp a * Real.exp (b-a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
    have p := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [e] at p
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) (Real.exp_le_one_iff.mpr ha)]
  rcases le_total a b with h|h
  · rw [abs_sub_comm,abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact aux _ _ hb h
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
  exact aux _ _ ha h

lemma exp_gap {a : ℝ} (ha : a ≤ 0) : |Real.exp a - 1| ≤ |a| := by
  simpa using exp_contract ha le_rfl

lemma step_sum (q : Step k) (A : Finset (Fin k)) {F : Plane → ℝ} {D : ℝ}
    (hd : 0 ≤ D) (hx : ∀ i, |F (x i)| ≤ D)
    (hu : ∀ i, |F ((x+shift q) i)-F (x i)| ≤ D*‖shift q‖) :
    |(∑ i ∈ A, F ((x+shift q) i)) - ∑ i ∈ omitAt q A, F (x i)| ≤ D*|divisor q| := by
  rcases q with ⟨⟨i,_|j⟩,t⟩
  · simp only [shift,omitAt,divisor,ite_true,add_zero,abs_one,mul_one]
    by_cases h : i ∈ A
    · rw [← add_sum_erase _ _ h,add_sub_cancel_right]; exact hx _
    rw [erase_eq_of_notMem h,sub_self,abs_zero]; exact hd
  let q : Step k := ((i,some j),t)
  have e : omitAt q A = A := by simp [omitAt,q]
  rw [e,← sum_sub_distrib]
  have h (a) (ha : a ≠ i) : F ((x+shift q) a)-F (x a) = 0 := by
    simp [q,shift,dir,ha]
  by_cases hi : i ∈ A
  · rw [sum_eq_single_of_mem i hi (fun a _ ha => h a ha)]
    exact (hu i).trans (mul_le_mul_of_nonneg_left (step_length _) hd)
  rw [sum_eq_zero (fun a ha => h a (ne_of_mem_of_not_mem ha hi)),abs_zero]
  positivity

end Orient.Thin.Cluster
