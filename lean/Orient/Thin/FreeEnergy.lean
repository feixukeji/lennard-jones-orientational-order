import Orient.Thin.PlaneBounds

/-! For a fixed finite set, removing all images in the limit. The bound
used here is for a fixed separation vector, not uniform in the set. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {m n : ℝ}

theorem fullSum_limit (hn : 2 < n) (hm : n < m) (x : Plane) :
    Tendsto (fun j => fullSum m n (growing j) x) atTop (𝓝 (Gen.V m n ‖x‖)) := by
  obtain ⟨D,hD,_,hV⟩ := V_bounds hn hm
  let f := fun (j : ℕ) (v : ℤ × ℤ) => Gen.V m n ‖x + (growing j).shift v‖
  let g := fun v : ℤ × ℤ => if v = 0 then Gen.V m n ‖x‖ else 0
  let C := D * (1+‖x‖)^n
  have hC : 0 < C := by unfold C; positivity
  have hv (v : ℤ × ℤ) : Tendsto (fun j => f j v) atTop (𝓝 (g v)) := by
    by_cases he : v = 0
    · simp [f,g,he]
    rw [show g v = 0 from ite_eq_right he,tendsto_zero_iff_norm_tendsto_zero]
    have hL : Tendsto (fun j => ‖x + (growing j).shift v‖) atTop atTop := by
      refine tendsto_atTop_mono (fun j => ?_) (tendsto_atTop_add_const_right atTop (-‖x‖) grows)
      have h := norm_sub_le (x + (growing j).shift v) x
      rw [add_sub_cancel_left] at h
      linarith [(growing j).shift_lower he]
    have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < n)).comp
      (tendsto_atTop_add_const_left atTop 1 hL)).const_mul D
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hL.eventually (eventually_ge_atTop 1)] with j hj
    rw [Real.norm_eq_abs]; exact (hV _ hj).2
  have hs := ((shift_summable (by norm_num [growing] : 4 < (growing 0).L) hn).mul_left C).add
    (show Summable fun v => ‖g v‖ from summable_of_ne_finset_zero (s := {0}) fun v hv => by
      simp only [Finset.mem_singleton] at hv; simp [g,hv])
  have h := tendsto_tsum_of_dominated_convergence hs hv (by
    filter_upwards [grows.eventually (eventually_ge_atTop (1+‖x‖))] with j hj v
    by_cases he : v = 0
    · have h0 := kd_pos n ((growing 0).shift v)
      have eq : f j v = g v := by simp [f,g,he]
      rw [eq]; exact le_add_of_nonneg_left (mul_nonneg hC.le h0.le)
    refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    have h1 := norm_sub_le (x + (growing j).shift v) x
    rw [add_sub_cancel_left] at h1
    have h2 : 1 ≤ ‖x+(growing j).shift v‖ := by linarith [(growing j).shift_lower he]
    have h3 : ‖(growing 0).shift v‖ ≤ ‖(growing j).shift v‖ := by
      rw [Period.shift,Period.shift,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
        norm_triPoint (growing 0).pos.le,norm_triPoint (growing j).pos.le]
      gcongr
      simp [growing]
    unfold C
    rw [Real.norm_eq_abs,mul_assoc]
    refine (hV _ h2).2.trans (mul_le_mul_of_nonneg_left
      (kd_le_of (by linarith : 0 ≤ n) (by positivity : 0 < 1+‖x‖) (u := x+(growing j).shift v)
        ?_) hD.le)
    nlinarith [norm_nonneg x])
  simpa only [g,tsum_ite_eq,fullSum,f] using h

def wrapSet (p : Period) (X : Sites) := X.image p.fold

lemma wrap_dom (p : Period) (X : Sites) : OnTorus p (wrapSet p X) := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  exact p.fold_mem _

lemma fullSum_fold₂ (p : Period) (m n : ℝ) (x y : Plane) :
    fullSum m n p (p.fold x - p.fold y) = fullSum m n p (x-y) := by
  rw [fullSum_fold,Period.fold,show x-(y-p.shift (p.index y))=x-y+p.shift (p.index y) by abel,
    fullSum_shift]

lemma interaction_wrapped (hn : 2 < n) (hm : n < m) {p : Period} (hp : 4 < p.L)
    {X Y : Sites} (hx : InjOn p.fold X) (hy : InjOn p.fold Y) :
    p.interaction m n (conf (wrapSet p X)) (conf (wrapSet p Y)) =
      ∑ x ∈ X, ∑ y ∈ Y, fullSum m n p (x-y) := by
  rw [Period.interaction,central_sum,sites_conf (wrap_dom _ _),wrapSet,Finset.sum_image hx]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [field_eq hp hn hm,sites_conf (wrap_dom _ _),wrapSet,Finset.sum_image hy]
  exact Finset.sum_congr rfl fun y _ => fullSum_fold₂ _ _ _ _ _

def freeAction (m n μ : ℝ) (X : Sites) :=
  (1/2 : ℝ) * (∑ x ∈ X, ∑ y ∈ X, Gen.V m n ‖x-y‖) - μ*X.card

lemma fit (X : Sites) : ∀ᶠ j in atTop, (growing j).SmallWindow X := by
  obtain ⟨R,hR⟩ := X.finite_toSet.isBounded.exists_norm_le
  filter_upwards [grows.eventually (eventually_gt_atTop (2*R))] with j hj x hx y hy
  linarith [norm_sub_le x y,hR x hx,hR y hy]

lemma action_limit (hn : 2 < n) (hm : n < m) (μ : ℝ) (X : Sites) :
    Tendsto (fun j => (growing j).action m n μ (conf (wrapSet (growing j) X))) atTop
      (𝓝 (freeAction m n μ X)) := by
  have h := tendsto_finsetSum X fun x _ => tendsto_finsetSum X fun y _ => fullSum_limit hn hm (x-y)
  refine ((h.const_mul (1/2)).sub_const (μ*X.card)).congr' ?_
  filter_upwards [fit X,grows.eventually (eventually_gt_atTop 4)] with j hj h4
  have hi := (growing j).small_inj hj
  rw [Period.action,Period.energy_eq _ hn hm,interaction_wrapped hn hm h4 hi hi,
    (wrap_dom _ _).central,ncard_coe_finset,wrapSet,Finset.card_image_iff.mpr hi]

lemma freeAction_iso (f : Plane ≃ᵢ Plane) (m n μ : ℝ) (X : Sites) :
    freeAction m n μ (X.image f) = freeAction m n μ X := by
  simp only [freeAction, Finset.sum_image f.injective.injOn,Finset.card_image_of_injective _ f.injective,
    ← dist_eq_norm,f.dist_eq]

end Orient.Thin
