import Orient.Swap.Cover

/-! Two elementary consequences of the winding test: confinement to a
convex set and stability under a translation small compared to the distance
to each edge. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {n : ℕ} {X : Patch} {x y : Plane}

lemma inside_convex (hn : 0 < n) (h : inside n X x)
    {K : Set Plane} (c : Convex ℝ K) (sub : ∀ v ∈ Concrete.boundary n, X v ∈ K) :
    x ∈ K := by
  by_contra out
  let z : Lattice := ((n:ℤ),0)
  have hz : z ∈ Concrete.boundary n := boundary_iff.mpr (by simp [z,rad])
  have d (v) (hv : v ∈ Concrete.boundary n) :
      x ∉ convexHull ℝ {X z,X v,X (Concrete.next v)} := fun t => out
    (convexHull_min (insert_subset (sub _ hz) (insert_subset (sub _ hv)
      (singleton_subset_iff.mpr (sub _ (next_step hn hv).1)))) c t)
  have eq : ∑ v ∈ Concrete.boundary n, turnAt x (X v) (X (Concrete.next v)) = 0 := by
    refine Eq.trans ?_ (boundary_sum hn (fun v => turnAt x (X z) (X v)))
    exact Finset.sum_congr rfl fun v hv => by linarith only [angle_add (d v hv)]
  exact (not_lt_of_ge Real.pi_pos.le) (h.2.trans_eq eq)

private lemma outside3 {u v w : Plane} {d : ℝ} (far : d < ‖u‖) (a : ‖v-u‖ ≤ d)
    (b : ‖w-u‖ ≤ d) : (0:Plane) ∉ convexHull ℝ {u,v,w} := by
  intro h
  have pos := (norm_nonneg _).trans a
  have in' : (0:Plane) ∈ Metric.closedBall u d := convexHull_min
    (insert_subset (Metric.mem_closedBall_self pos) (insert_subset
      (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
      (singleton_subset_iff.mpr (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])))))
    (convex_closedBall u d) h
  exact far.not_ge (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp in')

private lemma move_angle {u v : Plane} {d : ℝ} (far : d < ‖u-x‖)
    (h : ‖v-u‖+‖x-y‖ ≤ d) :
    turnAt y u v = turnAt x u v + (turnAt 0 (v-x) (v-y) - turnAt 0 (u-x) (u-y)) := by
  have a : ‖(v-x)-(u-x)‖ ≤ d := by
    rw [sub_sub_sub_cancel_right]
    linarith [norm_nonneg (x-y)]
  have b : ‖(u-y)-(u-x)‖ ≤ d := by
    rw [sub_sub_sub_cancel_left]
    linarith [norm_nonneg (v-u)]
  have g : ‖(v-y)-(u-x)‖ ≤ d := by
    rw [show v-y-(u-x) = (v-u)+(x-y) by abel]
    exact (norm_add_le ..).trans h
  have e := angle_add (outside3 far a g)
  have f := angle_add (outside3 far b g)
  simp only [turnAt,sub_zero] at e f ⊢
  linarith

lemma inside_move (hn : 0 < n) (h : inside n X x)
    (clear : ∀ v ∈ Concrete.boundary n, ‖X (Concrete.next v)-X v‖+‖x-y‖ < ‖X v-x‖) :
    inside n X y := by
  constructor
  · intro v hv hy
    have hf := clear _ hv
    let d := ‖X (Concrete.next v)-X v‖
    have seg : segment ℝ (X v) (X (Concrete.next v)) ⊆ Metric.closedBall (X v) d :=
      (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
        (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
    have a := Metric.mem_closedBall.mp (seg hy)
    rw [dist_eq_norm,norm_sub_rev] at a
    rw [norm_sub_rev x] at hf
    exact hf.not_ge ((norm_sub_le_norm_sub_add_norm_sub _ y _).trans
      (add_le_add_left a _))
  have eq : (∑ v ∈ Concrete.boundary n, turnAt y (X v) (X (Concrete.next v))) =
      ∑ v ∈ Concrete.boundary n, turnAt x (X v) (X (Concrete.next v)) := by
    conv_rhs => rw [← add_zero (∑ v ∈ Concrete.boundary n, turnAt x (X v) (X (Concrete.next v))),
      ← boundary_sum hn (fun v => turnAt 0 (X v-x) (X v-y)),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => move_angle (clear v hv) le_rfl
  exact h.2.trans_eq eq.symm

end Orient.Swap
