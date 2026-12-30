import Order.ListDirections
import Order.PowerHessian
import Order.VolumeValue

/-! Choose all spacing estimates at the geometry step of Table 1. -/
noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod
open Concrete FinVol

lemma geometry_large (w : Window) (K : ℝ) : ∀ᶠ a in table w, K ≤ a.geometryBound := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 15 < 26) K] with f l
  exact .of_forall fun _ _ _ => l.le

lemma list_table (w : Window) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → ∀ δ, 0 ≤ δ → PlaneNorm a.η U δ →
      ∀ x, Margin a x → ∀ {M : ℕ} (u v : Field M) (h : ℝ),
        |D₂ (totalList a U) (x,u) (h,v) (h,v)| ≤ a.geometryBound*δ*(sites M*h^2+edges v) := by
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  choose A hA bound using fun τ : Set.Ioi (0:ℝ) => list_joint_bound
    (radius_pos w).le (show 0 < η from he) τ.property
  let K (t : ℝ) := if h : 0 < t then A ⟨t⁻¹,inv_pos.mpr h⟩ else 0
  have large := after (by decide : 15 < 26) (fun f => K (f 3)) (by
    intro f j hj x
    rw [Function.update_of_ne (show 3 ≠ j by omega)])
  filter_upwards [large,knobs_large (by decide : 3 < 26) 0] with f l p
  have le : A ⟨(f 3)⁻¹,inv_pos.mpr p⟩ ≤ f 15 := by simpa only [K,dite_eq_left p] using l.le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with β hb
  intro y _ U H reg δ hd norm x m M u v h
  have nn := edges_nn v
  exact (bound _ m hb rfl rfl rfl reg norm hd u v h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hd)
      (by unfold sites; positivity))

lemma site_table (w : Window) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → ∀ δ, 0 ≤ δ → PlaneNorm a.η U δ →
      ∀ x, a.η < x →
        |site a U x| + |deriv (site a U) x| + |deriv (deriv (site a U)) x| ≤ a.geometryBound*δ := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  obtain ⟨C,_,d⟩ := site_derivatives (show 0 < η from he) (radius_pos w).le
  filter_upwards [knobs_large (by decide : 15 < 26) C] with f h
  refine .of_forall fun β y _ U H reg δ hd norm x hx => ?_
  exact (d (a := sample w q η L Ct ct f β y) rfl reg norm hd x hx).2.2.trans
    (mul_le_mul_of_nonneg_right h.le hd)

lemma pair_table (w : Window) :
    ∀ᶠ a in table w, ∀ M ≥ 4, ∀ x ∈ interval a.w, ∀ u : Field M,
      ContDiffAt ℝ 2 (jointPairs a M) (x,u) ∧ ∀ h v,
        |D₂ (jointPairs a M) (x,u) (h,v) (h,v)| ≤ a.geometryBound*(h^2*edges u+edges v) := by
  obtain ⟨K,_,p⟩ := pair_joint_bound w
  filter_upwards [p,geometry_large w K] with a q g
  intro M m x hx u
  refine ⟨(q _ m _ hx u).1,?_⟩
  intro h v
  exact ((q _ m _ hx u).2 h v).trans
    (mul_le_mul_of_nonneg_right g (add_nonneg (mul_nonneg (sq_nonneg _) (edges_nn _)) (edges_nn _)))

end Orient.Vib.Mod
