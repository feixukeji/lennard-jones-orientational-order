import Order.ResponsePrice
import Order.TransferWork
import Order.SpacingRemainder

/-! Uniform finite-volume response estimates on the full spacing
interval, including changes in both the correction and the cutoff. -/
noncomputable section
open LJ Filter
namespace Orient.Vib.Mod
open Concrete FinVol

set_option maxHeartbeats 1600000 in
theorem parameters_uniform (A : ℝ) (ha : 0 < A) : Uniform D fun r _ =>
    ∃ B ≥ A, 15*B ≤ r.a.Fbudget ∧ Parameters r B := by
  intro w
  obtain ⟨V,hv,value⟩ := model_value w
  obtain ⟨c,C,hc,_,forms⟩ := complete_forms w
  obtain ⟨b,hb,rem⟩ := correction_remainders w
  filter_upwards [value,forms,rem,cost_table w,slope_table w,slope_change_table w,
    change_force w,geometry_large w 1,price_room A V c b w]
    with a val form re ct st sc force large room
  intro num valid _ U _
  let r := D.run a U
  let G := a.geometryBound
  let B := responsePrice A V c b G
  have hg : 0 < G := zero_lt_one.trans_le large
  have hn : 0 ≤ a.normBudget := valid.2.2.2.2.2.2.2.2.2.2.1.le
  have ns : a.normBudget ≤ 1 := (show Numeric a from num).reserve
  obtain ⟨ga,gb,gr,gt,gc,gd⟩ := price_parts ha hv hc hb hg
  have eps : 0 < c/4 := by positivity
  have rate : 0 < responseRate G c := by unfold responseRate; positivity
  have fee : 0 < shiftRate G c := by unfold shiftRate; positivity
  have law {T} (h : ReferenceInput r T) {M} (hm : 4 ≤ M) {x}
      (hx : x ∈ interval a.w) : Valid a T x c C M := by
    obtain ⟨L,_,reg,_⟩ := h.1
    exact form T L reg (reference_norm h) x hx M hm
  have calcAt {T} (h : ReferenceInput r T) {M} (hm : 4 ≤ M) :=
    ct _ _ h.1.choose_spec.2.1 (reference_norm h) hn ns M hm
  have smooth {T} (h : ReferenceInput r T) {M} (hm : 4 ≤ M) :=
    fun x hx u => (calcAt h hm x hx u).1
  have bound {T} (h : ReferenceInput r T) {M} (hm : 4 ≤ M) :=
    fun x hx u => (calcAt h hm x hx u).2
  have scoreAt {T} (h : ReferenceInput r T) {M} (hm : 4 ≤ M) (k n) {x}
      (hx : x ∈ interval a.w) := score_budget (law h hm hx) (by omega) k n
    (show 0 ≤ 3*G^2 by positivity) (smooth h hm x hx)
    (st T _ h.1.choose_spec.2.1 (reference_norm h) hn ns M hm x hx)
  refine ⟨B,ga,room,?_,?_⟩
  · intro T ht k
    filter_upwards [eventually_ge_atTop 4] with M hm
    refine .of_forall fun n => ?_
    have p : 0 < M := by omega
    have tr := ht.1.choose_spec.2.1
    have size := val T _ tr (reference_norm ht) hn ns
    refine ⟨?_,?_,?_⟩
    · intro x hx
      have e := add_le_add (size x hx M hm k n) (scoreAt ht hm k n hx).2
      rw [← add_mul] at e
      exact e.trans (mul_le_mul_of_nonneg_right gb (sq_nonneg _))
    · intro x hx y hy
      exact model_remainder (law ht hm hx) (law ht hm hy) p hx hy (scoreAt ht hm k n hx).1
        (by positivity : 0 ≤ 3*G) gr (smooth ht hm) (bound ht hm)
    intro x hx y hy
    refine transfer_work (law ht hm hx) (law ht hm hy) p (smooth ht hm x hx) (smooth ht hm y hy)
      (scoreAt ht hm k n hx).1 (scoreAt ht hm k n hy).1 rate.le fee.le gt ?_ ?_
    · intro t h u v
      exact score_work (J := interval a.w) (convex_Ioo _ _) _ (by positivity : 0 < 3*G)
        (smooth ht hm) (bound ht hm) hx hy u v eps t h
    intro t h u v
    rw [abs_sub_comm]
    exact force_work (J := interval a.w) (convex_Ioo _ _) _ (by positivity : 0 < 3*G)
      (smooth ht hm) (bound ht hm) hx hy u v eps t h
  intro T ht W hw δ hd norm k x hx
  filter_upwards [eventually_ge_atTop 4] with M hm
  refine .of_forall fun n => ?_
  have p : 0 < M := by omega
  have tr := ht.1.choose_spec.2.1
  have wr := hw.1.choose_spec.2.1
  obtain ⟨l,m,_⟩ := re T W _ _ tr wr (reference_norm ht) (reference_norm hw)
    hn δ hd norm M hm k n x hx
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right gd
    (show 0 ≤ sites M from sq_nonneg _)) hd
  obtain ⟨f,hf,ef⟩ := l
  obtain ⟨g,hg',eg⟩ := m
  refine ⟨⟨f,hf.mono le,ef⟩,⟨g,hg'.mono le,eg⟩,?_⟩
  have ss (u : Field M) :=
    sc T W _ _ tr wr (reference_norm ht) (reference_norm hw) hn δ hd norm x hx M hm u
      (fun y hy => smooth ht hm y hy u) (fun y hy => smooth hw hm y hy u)
  refine transfer_work (law ht hm hx) (law hw hm hx) p (smooth ht hm x hx) (smooth hw hm x hx)
    (scoreAt ht hm k n hx).1 (scoreAt hw hm k n hx).1
    (show 0 ≤ responseRate G c+3*G^2 by positivity) (show 0 ≤ G^2/(c/4) by positivity)
    gc ?_ ?_
  · exact score_change hx hd (by positivity : 0 < 3*G) (by positivity : 0 ≤ 3*G^2)
      eps (smooth hw hm) (bound hw hm) ss
  intro t h u v
  exact force T W _ _ tr wr δ hd norm x hx (smooth ht hm x hx) (smooth hw hm x hx)
    u v _ t eps h

end Orient.Vib.Mod

namespace Orient.Vib
open Concrete FinVol

theorem responses_uniform : Uniform D fun r _ =>
    ∃ B, Responses r (interval r.a.w) B := by
  obtain ⟨A,hA,fam⟩ := Mod.families midpointTransport brascampLieb
  intro w
  obtain ⟨δ,hd,h⟩ := fam w
  filter_upwards [h,Mod.small_lists hd w,Mod.parameters_uniform A hA w,domains w]
    with a q lists pars dom
  intro m v c U hu
  obtain ⟨B,le,price,p⟩ := pars m v c U hu
  obtain ⟨F⟩ := q U (lists m v c U hu) B le p
  exact ⟨_,F.responses midpointTransport dom price⟩

end Orient.Vib
