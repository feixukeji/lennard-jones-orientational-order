import Order.SmallLists
import Order.SiteChange

/-! Uniform constants for perturbations of the correction. The constant
in the site bound is fixed before the geometric budget. The list Hessian
can be made small at the final temperature step, even for differences
with arbitrarily small plane norm. -/
noncomputable section
open LJ Filter Topology
namespace Orient.Vib.Mod
open Concrete

theorem difference_lists (w : Window) :
    ∀ᶠ a in table w, 0 ≤ listRadius a ∧ 10*pathCost (listRadius a) ≤ a.geometryBound ∧
      ∀ U L, Regular a.η L U → ∀ δ, 0 ≤ δ → PlaneNorm a.η U δ →
        ∀ x ∈ FinVol.interval a.w, ∀ M, ListBound a U x δ M := by
  suffices H : ∀ᶠ a in table w, 0 ≤ listRadius a ∧ 10*pathCost (listRadius a) ≤ a.geometryBound ∧
      ∀ U L, Regular a.η L U → ∀ δ, 0 ≤ δ → PlaneNorm a.η U δ →
        ∀ x, Margin a x → ∀ M, ListBound a U x δ M by
    filter_upwards [H,FinVol.domains w] with a h dom
    exact ⟨h.1,h.2.1,fun U L reg δ hd norm x hx => h.2.2 U L reg δ hd norm x (dom.margin x hx)⟩
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 3 < 26) 0,
    knobs_large (by decide : 15 < 26) (10*pathCost (radius w))] with f t s
  obtain ⟨A,_,h⟩ := correction_hessian (radius_pos w).le (show 0 < η from he) (inv_pos.mpr t)
    (by norm_num : (4:ℝ)/63 ≤ 3/32)
  filter_upwards [eventually_ge_atTop A] with β b
  intro y _
  refine ⟨(radius_pos w).le,s.le,?_⟩
  intro U H reg δ hd norm x m M k _ i u v
  have le : A*δ/β ≤ δ := (div_le_iff₀ (show 0 < β from m.beta)).mpr
    ((mul_le_mul_of_nonneg_right b hd).trans_eq (mul_comm _ _))
  obtain ⟨d,mem,p⟩ := h m rfl rfl rfl reg norm hd k i u v
  exact ⟨d,mem,p.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (by positivity)) (sq_nonneg _))⟩

theorem difference_site (w : Window) :
    ∀ᶠ a in table w, ∀ U W L H D, Regular a.η L U → Regular a.η H W →
      PlaneNorm a.η U D → PlaneNorm a.η W D → 0 ≤ D →
      ∀ δ, 0 ≤ δ → PlaneNorm a.η (U-W) δ → ∀ x, a.η < x →
        |site a U x-site a W x| + |deriv (site a U) x-deriv (site a W) x| ≤
          a.geometryBound*δ := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  obtain ⟨C,_,h⟩ := site_sensitivity (show 0 < η from he) (radius_pos w).le
  filter_upwards [knobs_large (by decide : 15 < 26) C] with f t
  refine .of_forall fun β y _ U W L' H D reg sm g u hD δ hd norm x hx => ?_
  exact (h (a := sample w q η L Ct ct f β y) rfl reg sm g u hD norm hd x hx).trans
    (mul_le_mul_of_nonneg_right t.le hd)

end Orient.Vib.Mod
