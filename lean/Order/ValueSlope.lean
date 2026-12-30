import Order.CostDirections

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete FinVol

theorem slope_table (w : Window) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → a.normBudget ≤ 1 → ∀ M ≥ 4, ∀ x ∈ interval a.w, ∀ u : Field M,
        |fderiv ℝ (costAt a U M) (x,u) (1,0)| ≤ 3*a.geometryBound^2*massScale u := by
  obtain ⟨K,hk,p⟩ := slope_size w
  have hw : ∀ᶠ a in table w, a.w = w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [hw,cost_table w,cost_size w,geometry_large w K] with a e h f big
  intro U L reg norm hd small M hm x hx u
  rw [← e] at p
  have b := h U L reg norm hd small M hm
  have l := f U L reg norm hd small
  have g := hk.trans_le big
  have d := massScale_nn u
  have t := p (fun y => costAt a U M (y,u)) (3*a.geometryBound*massScale u)
    (by positivity) (fun y hy => by
      obtain ⟨s,_,eq⟩ := partial_derivatives _ u (b y hy u).1
      refine ⟨s,(l y hy _ hm _).trans (by linarith [mul_nonneg g.le d]),?_⟩
      rw [eq]
      have z : edges (0 : Field M) = 0 := by simpa using edges_smul u 0
      simpa only [one_pow,one_mul,z,add_zero] using (b y hy u).2 1 0) x hx
  rw [(partial_derivatives _ u (b x hx u).1).2.1] at t
  exact t.trans ((mul_le_mul_of_nonneg_right big (by positivity)).trans_eq (by ring))

theorem slope_change_table (w : Window) :
    ∀ᶠ a in table w, ∀ U W L H, Regular a.η L U → Regular a.η H W →
      PlaneNorm a.η U a.normBudget → PlaneNorm a.η W a.normBudget → 0 ≤ a.normBudget →
      ∀ δ, 0 ≤ δ → PlaneNorm a.η (U-W) δ → ∀ x ∈ interval a.w, ∀ M ≥ 4, ∀ u : Field M,
        (∀ y ∈ interval a.w, ContDiffAt ℝ 2 (costAt a U M) (y,u)) →
        (∀ y ∈ interval a.w, ContDiffAt ℝ 2 (costAt a W M) (y,u)) →
        |fderiv ℝ (costAt a U M) (x,u) (1,0)-fderiv ℝ (costAt a W M) (x,u) (1,0)| ≤
          3*a.geometryBound^2*δ*massScale u := by
  obtain ⟨K,hk,p⟩ := slope_size w
  have hw : ∀ᶠ a in table w, a.w = w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [hw,list_cost_table w,changed_cost_size w,geometry_large w K,
    domains w,difference_lists w] with a e h f big dom rad
  intro U W L H reg sm r s hn δ hd norm x hx M hm u su sw
  rw [← e] at p
  let F := listCostAt a (U-W) M
  have b (y) (hy : y ∈ interval a.w) := h _ _ (regular_sub reg sm) _ hd norm y hy u
  have eq (y) (hy : y ∈ interval a.w) :=
    cost_change_near dom hy reg sm (by omega : 0 < M) u r s hn rad.1
  have l := f U W L H reg sm r s hn δ hd norm
  have g := hk.trans_le big
  have d := massScale_nn u
  have t := p (fun y => F (y,u)) (2*a.geometryBound*δ*massScale u)
    (by positivity) (fun y hy => by
      obtain ⟨j,_,a₂⟩ := partial_derivatives F u (b y hy).1
      refine ⟨j,?_,?_⟩
      · have v := l y hy u
        change |F (y,u)| ≤ _
        unfold F
        rw [← (eq y hy).eq_of_nhds]
        exact v.trans (by linarith [show 0 ≤ a.geometryBound*δ*massScale u by positivity])
      rw [a₂]
      have z : edges (0 : Field M) = 0 := by simpa using edges_smul u 0
      simpa only [one_pow,one_mul,z,add_zero] using (b y hy).2 1 0) x hx
  rw [(partial_derivatives F u (b x hx).1).2.1] at t
  have same : fderiv ℝ (costAt a U M) (x,u)-fderiv ℝ (costAt a W M) (x,u) =
      fderiv ℝ F (x,u) := by
    rw [← fderiv_fun_sub ((su x hx).differentiableAt (by norm_num))
      ((sw x hx).differentiableAt (by norm_num))]
    exact (eq x hx).fderiv_eq
  rw [← sub_apply,same]
  refine t.trans ?_
  have m := mul_le_mul_of_nonneg_right big (show 0 ≤ 2*a.geometryBound*δ*massScale u by positivity)
  linarith only [m,show 0 ≤ a.geometryBound^2*δ*massScale u by positivity]

end Orient.Vib.Mod
