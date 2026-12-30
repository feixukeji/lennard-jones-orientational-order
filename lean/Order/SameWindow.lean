import Order.ImageWeights

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Thin.Cluster

section
variable {ι : Type} {k : ℕ} {p : Period} {R : ℝ} {z : Plane} {x : Args k} {y : ι → Plane}

-- The ordered pairs include the diagonal, so the discount removes self-images too.
private lemma discount_freeAction [Fintype ι] [DecidableEq ι] (w : Window) (β μ : ℝ)
    (hp : 4 < p.L) (hr : 4*R < p.L) (hy : ∀ i, y i ∈ Metric.ball z R)
    (hi : Function.Injective y) :
    discount (edgeMultiplier w β p y) univ (gasWeight w β μ p (p.fold ∘ y)) =
      fun C => Real.exp (-β * freeAction w.m w.n μ (C.image y)) := by
  funext C
  have hn : 2 < w.n := by linarith [w.hn]
  have hf : univ.filter (fun e : ι × ι => ({e.1,e.2} : Finset ι) ⊆ C) = C ×ˢ C := by
    ext e
    simp [insert_subset_iff]
  have hj : Set.InjOn p.fold (C.image y : Set Plane) := by
    refine (p.small_inj (ball_fit z hr)).mono ?_
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact hy i
  have he : C.image (p.fold ∘ y) = wrapSet p (C.image y) := image_image.symm
  rw [discount,← prod_filter,hf,prod_product,gasWeight,he,p.weight_action,Period.action,
    p.energy_eq hn w.hm,interaction_wrapped hn w.hm hp hj hj,(wrap_dom _ _).central,
    Set.ncard_coe_finset,wrapSet,card_image_iff.mpr hj,freeAction]
  simp only [edgeMultiplier,← Real.exp_sum,← Real.exp_add,← mul_sum,sum_image hi.injOn,
    images,sum_sub_distrib]
  congr 1
  ring

private lemma pair_boltzmann (w : Window) (β : ℝ) {u v : Plane}
    (hr : 4*R < p.L) (hu : u ∈ Metric.ball z R) (hv : v ∈ Metric.ball z R) :
    Real.exp (β * images w p (u-v)) * pair w.m w.n β p (u-p.fold v) =
      boltzmann w.m w.n β (u-v) := by
  have he : u-p.fold v = u-v+p.shift (p.index v) := by rw [Period.fold]; abel
  by_cases h : u = v
  · have h0 : pair w.m w.n β p 0 = 0 := ite_eq_left ⟨0,by simp⟩
    rw [he,pair_shift,h,sub_self,h0,mul_zero,boltzmann,ite_eq_left rfl]
  have hd : p.fold u ≠ p.fold v := fun e => h (p.small_inj (ball_fit z hr) hu hv e)
  rw [pair_off _ _ _ (p.fold_mem v) hd,he,fullSum_shift,← Real.exp_add,boltzmann,
    ite_eq_right (sub_ne_zero.mpr h),images]
  congr 1
  ring

private def planeActivity (w : Window) (β η : ℝ) (y : ι → Plane) (m : ℕ)
    (x : Args k) (A : Finset (Fin k)) (i : ι) (t : Fin k ⊕ ι → Fin (m+1)) :=
  (∏ j ∈ A, boltzmann w.m w.n β (x j-y i)) *
    (1 - ∏ j ∈ A, if t (.inl j) < t (.inr i) then radial η (x j-y i) else 1)

private lemma rankFamily_plane (w : Window) (β η : ℝ) (hr : 4*R < p.L)
    (hx : ∀ j, x j ∈ Metric.ball z R) (hy : ∀ i, y i ∈ Metric.ball z R)
    (m : ℕ) (A : Finset (Fin k)) (i : ι) (t : Fin k ⊕ ι → Fin (m+1)) :
    Real.exp (β * ∑ j ∈ A, images w p (x j-y i)) * rankFamily w β η p y m i t x A =
      planeActivity w β η y m x A i t := by
  have he (j) : edge η p (x j) (p.fold (y i)) = radial η (x j-y i) := by
    change step01 ((d p (x j) (p.fold (y i))-η)/η) = _
    rw [d_symm,d_fold,d_symm,flat_ball hr (hx j) (hy i)]
    rfl
  simp only [rankFamily,activity,Function.comp_apply,external,rejectAt,he,planeActivity]
  rw [← mul_assoc,mul_sum,Real.exp_sum,← prod_mul_distrib]
  exact congrArg (· * _) (prod_congr rfl fun j _ => pair_boltzmann w β hr (hx j) (hy i))

private lemma imageTensor_plane [Fintype ι] [DecidableEq ι] (w : Window) (β μ η : ℝ)
    (hp : 4 < p.L) (hr : 4*R < p.L) (hx : ∀ i, x i ∈ Metric.ball z R)
    (hy : ∀ i, y i ∈ Metric.ball z R) (hi : Function.Injective y)
    (m : ℕ) (a : ι) (A : Finset (Fin k)) :
    imageTensor w β μ η p y m a x A =
      rooted (moment (fun C => Real.exp (-β * freeAction w.m w.n μ (C.image y)))
        (planeActivity w β η y m x A)) a (univ.erase a) := by
  let H := fun C : Finset ι => Real.exp (-β * freeAction w.m w.n μ (C.image y))
  let F := fun i t => rankFamily w β η p y m i t x A
  let b := fun i => Real.exp (β * ∑ j ∈ A, images w p (x j-y i))
  have h0 : moment H F ∅ = 1 := by simp [moment_apply,H,freeAction]
  have hs : scale b (moment H F) = moment H (planeActivity w β η y m x A) := by
    funext C
    rw [scale,moment_apply,moment_apply,mul_left_comm]
    refine congrArg (H C * ·) ?_
    rw [mul_expect]
    refine expect_congr rfl fun t _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => rankFamily_plane w β η hr hx hy m A i t
  rw [imageTensor,tensor,discount_freeAction w β μ hp hr hy hi,fieldMultiplier,mul_sum,
    Real.exp_sum,← scale_rooted b h0 (mem_univ a),hs]

end

theorem imageTensor_equal {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (w : Window) (β μ η : ℝ) {p q : Period} {R : ℝ} {z : Plane} {x : Args k}
    {y : ι → Plane} (hp : 4 < p.L) (hq : 4 < q.L)
    (hr : 4*R < p.L) (hs : 4*R < q.L) (hx : ∀ i, x i ∈ Metric.ball z R)
    (hy : ∀ i, y i ∈ Metric.ball z R) (hi : Function.Injective y)
    (m : ℕ) (a : ι) (A : Finset (Fin k)) :
    imageTensor w β μ η p y m a x A = imageTensor w β μ η q y m a x A := by
  rw [imageTensor_plane w β μ η hp hr hx hy hi,imageTensor_plane w β μ η hq hs hx hy hi]

end Orient.Thin.Cluster
