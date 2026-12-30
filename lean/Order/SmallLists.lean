import Order.ListHessian
import Orient.Vib.Mod.Family

/-! Absorb the correction at the temperature step of Table 1.
The estimate is simultaneous in the correction, side, spacing, site,
displacement and variation. -/
noncomputable section
open LJ Filter Topology
namespace Orient.Vib.Mod
open Concrete

lemma list_budget (w : Window) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      ∀ x ∈ FinVol.interval a.w, ∀ M, ListBound a U x δ M := by
  suffices H : ∀ᶠ a in table w,
      ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
        ∀ x, Margin a x → ∀ M, ListBound a U x δ M by
    filter_upwards [FinVol.domains w,H] with a dom h
    exact fun U L reg norm x hx => h U L reg norm x (dom.margin x hx)
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 3 < 26) 0,knobs_large (by decide : 10 < 26) 0]
    with g t n
  have ht := inv_pos.mpr t
  have hn := inv_pos.mpr n
  obtain ⟨A,ha,h⟩ := correction_hessian (radius_pos w).le (show 0 < η from he) ht
    (by norm_num : (4:ℝ)/63 ≤ 3/32)
  filter_upwards [eventually_ge_atTop (A*(g 10)⁻¹/δ)] with β hb
  intro y _ U L' reg norm x m M k _ i u v
  have le : A*(g 10)⁻¹/β ≤ δ :=
    (div_le_iff₀ (show 0 < β from m.beta)).mpr ((div_le_iff₀' hd).mp hb)
  obtain ⟨d,mem,b⟩ := h m rfl rfl rfl reg norm hn.le k i u v
  exact ⟨d,mem,b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (by positivity)) (sq_nonneg _))⟩

theorem small_lists {δ : ℝ} (hd : 0 < δ) :
    Uniform D fun r _ => SmallLists r δ := by
  intro w
  filter_upwards [list_budget w hd] with a b
  intro _ _ _ U _ V hv M _ x hx
  obtain ⟨L,_,reg,_⟩ := hv.1
  exact b V L reg (reference_norm hv) x hx M

theorem complete_forms (w : Window) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ a in table w, ∀ U L, Regular a.η L U →
      PlaneNorm a.η U a.normBudget → ∀ x ∈ FinVol.interval a.w, ∀ M ≥ 4, Valid a U x c C M := by
  obtain ⟨δ,c,C,hd,hc,hC,form⟩ := uniform_forms w
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [form,list_budget w hd] with a f b
  exact fun U L reg norm x hx M hm => f U L reg x hx M hm (b U L reg norm x hx M)

end Orient.Vib.Mod
