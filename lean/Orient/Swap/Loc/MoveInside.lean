import Orient.Swap.Loc.Winding

/-! For a vertex one lattice spacing from the retained polygon, use the
distance to an edge midpoint when comparing winding numbers. -/
noncomputable section
open LJ Set Orient.Concrete
namespace Orient.Swap

variable {n : ℕ} {F : Patch} {x y u v : Plane} {l : ℝ}

lemma midpoint_clear (hl : 0 < l) (hx : 0.99*l ≤ ‖u-x‖) (hv : 0.99*l ≤ ‖v-x‖)
    (he : ‖v-u‖ ≤ 1.01*l) :
    ∃ b : Plane, 0.6*l < ‖b-x‖ ∧ ‖u-b‖ ≤ 0.51*l ∧ ‖v-b‖ ≤ 0.51*l := by
  let b := (1/2:ℝ) • (u+v)
  have a : ‖b-x‖ = 1/2*‖(v-x)+(u-x)‖ := by
    rw [show b-x = (1/2:ℝ) • ((v-x)+(u-x)) by unfold b; module,
      norm_smul,Real.norm_of_nonneg (by norm_num)]
  have p := parallelogram_law_with_norm ℝ (v-x) (u-x)
  rw [sub_sub_sub_cancel_right] at p
  refine ⟨b,?_,?_,?_⟩
  · rw [a]
    nlinarith [pow_le_pow_left₀ (by positivity) hx 2,pow_le_pow_left₀ (by positivity) hv 2,
      pow_le_pow_left₀ (norm_nonneg _) he 2,norm_nonneg (v-x+(u-x))]
  · rw [show u-b = (-1/2:ℝ) • (v-u) by unfold b; module,norm_smul,Real.norm_eq_abs,
      abs_of_neg (by norm_num : (-1:ℝ)/2 < 0)]
    linarith
  rw [show v-b = (1/2:ℝ) • (v-u) by unfold b; module,norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  linarith

lemma midpoint_angle (hl : 0 < l) (hx : 0.99*l ≤ ‖u-x‖) (hv : 0.99*l ≤ ‖v-x‖)
    (he : ‖v-u‖ ≤ 1.01*l) (move : ‖x-y‖ ≤ l/100) :
    y ∉ segment ℝ u v ∧
    turnAt y u v = turnAt x u v + (turnAt 0 (v-x) (v-y) - turnAt 0 (u-x) (u-y)) := by
  obtain ⟨b,far,a,c⟩ := midpoint_clear hl hx hv he
  let K := Metric.closedBall (b-x) (0.6*l)
  have out : (0:Plane) ∉ K := by
    intro h
    exact far.not_ge (by rw [norm_sub_rev]; simpa [dist_eq_norm] using Metric.mem_closedBall.mp h)
  have mem (w : Plane) (hw : ‖w-b‖ ≤ 0.51*l) :
      w-x ∈ K ∧ w-y ∈ K := by
    unfold K
    rw [Metric.mem_closedBall,Metric.mem_closedBall,dist_eq_norm,dist_eq_norm,
      sub_sub_sub_cancel_right,show w-y-(b-x) = (w-b)+(x-y) by abel]
    constructor <;> linarith [norm_add_le (w-b) (x-y)]
  have a' := mem u a
  have c' := mem v c
  have tri (w : Plane) (hw : w ∈ K) : (0:Plane) ∉ convexHull ℝ {u-x,w,v-y} :=
    fun h => out (convexHull_min (insert_subset a'.1
      (insert_subset hw (singleton_subset_iff.mpr c'.2))) (convex_closedBall ..) h)
  constructor
  · intro h
    have hb := (convex_closedBall b (0.51*l)).segment_subset
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact a))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact c)) h
    have e := Metric.mem_closedBall.mp hb
    rw [dist_eq_norm] at e
    linarith [norm_sub_le_norm_sub_add_norm_sub b y x,norm_sub_rev b y,norm_sub_rev x y]
  have r := angle_add (tri _ c'.1)
  have t := angle_add (tri _ a'.2)
  simp only [turnAt,sub_zero] at r t ⊢
  linarith

lemma inside_perturb (hn : 0 < n) (hl : 0 < l) (h : inside n F x)
    (sep : ∀ w ∈ Concrete.boundary n, 0.99*l ≤ ‖F w-x‖)
    (edge : ∀ w ∈ Concrete.boundary n, ‖F (Concrete.next w)-F w‖ ≤ 1.01*l)
    (move : ‖x-y‖ ≤ l/100) : inside n F y := by
  have e (w) (hw : w ∈ Concrete.boundary n) := midpoint_angle hl (sep w hw)
    (sep _ (next_step hn hw).1) (edge w hw) move
  refine ⟨fun w hw => (e _ hw).1,?_⟩
  have eq : (∑ w ∈ Concrete.boundary n, turnAt y (F w) (F (Concrete.next w))) =
      ∑ w ∈ Concrete.boundary n, turnAt x (F w) (F (Concrete.next w)) := by
    conv_rhs => rw [← add_zero (∑ w ∈ Concrete.boundary n, turnAt x (F w) (F (Concrete.next w))),
      ← boundary_sum hn (fun w => turnAt 0 (F w-x) (F w-y)),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw => (e _ hw).2
  exact h.2.trans_eq eq.symm

end Orient.Swap
