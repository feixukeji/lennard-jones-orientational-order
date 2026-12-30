import Order.ImageWeights

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Thin.Cluster

theorem field_step {ι : Type} [Fintype ι] {k : ℕ}
    {w : Window} {C β : ℝ} {p : Period} {R : ℝ} {z : Plane} {x : Args k}
    {y : ι → Plane} {q : Step k} (h : ImageEstimate w C) (hc : 0 < C)
    (hp : 4 < p.L) (hb : 0 < β) (hr : 4*R < p.L)
    (hx : ∀ i, x i ∈ Metric.ball z R) (hu : ∀ i, (x+shift q) i ∈ Metric.ball z R)
    (hy : ∀ i, y i ∈ Metric.ball z R) (A : Finset (Fin k)) :
    let n := (Fintype.card ι : ℝ)
    let D := C * β / p.L^6
    let f := fieldMultiplier w β p y (k := k)
    |f (x+shift q) A| ≤ 1 ∧ |f (x+shift q) A - 1| ≤ n * k * D ∧
      |endpoints q f x A| ≤ n * D := by
  intro n D f
  have hC : 0 ≤ C / p.L^6 := by positivity
  have sign (u : Args k) (hv : ∀ j, u j ∈ Metric.ball z R) (B : Finset (Fin k)) :
      β * ∑ i, ∑ j ∈ B, images w p (u j-y i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb.le (sum_nonpos fun i _ =>
      sum_nonpos fun j _ => (h p hp _ (in_disc hr (hv j) (hy i))).1)
  have total {g : ι → ℝ} {b : ℝ} (hg : ∀ i, |g i| ≤ b) :
      |β * ∑ i, g i| ≤ β * (n * b) := by
    rw [abs_mul,abs_of_pos hb]
    apply mul_le_mul_of_nonneg_left _ hb.le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_univ,nsmul_eq_mul,n] using
      sum_le_card_nsmul univ (fun i => |g i|) b fun i _ => hg i
  have hA := sign _ hu A
  dsimp only [f,fieldMultiplier,endpoints]
  refine ⟨?_,(exp_gap hA).trans ?_,?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr hA
  · calc
      _ ≤ β * (n * (k * (C / p.L^6))) := by
        refine total fun i => (abs_sum_le_sum_abs _ _).trans
          ((sum_le_card_nsmul _ _ (C / p.L^6) fun j _ =>
            (h p hp _ (in_disc hr (hu j) (hy i))).2.1).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_univ A)) hC
      _ = n * k * D := by unfold D; ring
  rw [abs_div]
  by_cases ht : divisor q = 0
  · rw [ht,abs_zero,div_zero]
    unfold n D
    positivity
  rw [div_le_iff₀ (abs_pos.mpr ht)]
  refine (exp_contract hA (sign x hx (omitAt q A))).trans ?_
  rw [← mul_sub,← sum_sub_distrib]
  calc
    _ ≤ β * (n * (C / p.L^6 * |divisor q|)) := by
      refine total fun i => step_sum (x := x) q A (F := fun a => images w p (a-y i)) hC
        (fun j => (h p hp _ (in_disc hr (hx j) (hy i))).2.1) ?_
      intro j
      refine ((h p hp _ (in_disc hr (hu j) (hy i))).2.2 _ (in_disc hr (hx j) (hy i))).trans
        (mul_le_mul_of_nonneg_left ?_ hC)
      rw [sub_sub_sub_cancel_right,Pi.add_apply,add_sub_cancel_left]
      exact norm_le_pi_norm (shift q) j
    _ = n * D * |divisor q| := by unfold D; ring

end Orient.Thin.Cluster
