import Order.ComparisonCharts
import Order.TraceTable

/-! The reference crystal. The two trace bounds and the finite-volume
responses use the same open interval, for every reference correction. -/
noncomputable section
open LJ Real Filter
namespace Orient.Vib
open Concrete FinVol

theorem traces_uniform : Uniform D fun r _ => Traces r (FinVol.interval r.a.w) := by
  intro w
  obtain ⟨A,_,low⟩ := Block.trace_low w
  obtain ⟨B,_,N,high⟩ := Block.comparison_charts w
  filter_upwards [low,high,domains w,Block.trace_table w (max A (2*traceCost B)) (max 16 N)]
    with a h₁ h₂ dom room
  intro _ valid _ U _ V hv k x hx M size big L le
  obtain ⟨H,_,reg,_⟩ := hv.1
  have norm := reference_norm hv
  have budget : 0 ≤ a.normBudget := valid.2.2.2.2.2.2.2.2.2.2.1.le
  have large : max 16 N ≤ M := room.2.1.trans size
  have hm : 16 ≤ M := (le_max_left _ _).trans large
  have mp : 0 < M := by omega
  constructor
  · intro t ht
    have one : startMass M ≤ 1 := by
      have p : 1 ≤ (M:ℝ) := by exact_mod_cast mp
      exact (div_le_one (by positivity : 0 < 2*(M:ℝ)^2)).mpr (by nlinarith)
    have he := ht.2.trans one
    have lp := mp.trans_le le
    have pt : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht.1
    exact (h₁ V H reg norm k x hx L (hm.trans le) t ht.1 he).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans room.1) (by linarith [log_nonpos pt.le he]))
  refine Block.unregularize reg (dom.margin x hx) mp le ((le_max_right ..).trans room.1) ?_
  exact fun n => h₂ V H reg norm budget x hx M ((le_max_right _ _).trans large) L le
    k n ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 100)).trans big)

theorem finite_bounds : FiniteBounds := by
  intro w
  filter_upwards [traces_uniform w,responses_uniform w,domains w] with a tr resp dom
  intro num val cold U hu
  obtain ⟨B,h⟩ := resp num val cold U hu
  exact ⟨_,B,dom.margin,tr num val cold U hu,h⟩

theorem branch_stability : BranchStability D := stability_of_finite finite_bounds

theorem stable_uniform : Uniform D fun r _ => Stability r :=
  branch_stability brascampLieb commonNoise

theorem control_uniform : Uniform D fun r _ => TorusControl r (spacings r.a) := by
  intro w
  filter_upwards [traces_uniform w,domains w] with a tr dom
  intro num val cold U hu V hv k x hx
  exact control cold num dom.margin (tr num val cold U hu) V hv k x (dom.extend hx)

theorem free_uniform : Uniform D fun r _ => ∀ j, r.Input j → FreeEnergy r j ∧ r.Spaced j := by
  intro w
  filter_upwards [stable_uniform w,control_uniform w,domains w] with a st ct dom
  intro num val cold U hu j inp
  have f := free_energy val cold num (fun x hx => dom.margin x (dom.extend hx))
    (ct num val cold U hu) (st num val cold U hu) inp
  exact ⟨f,Orient.spacing a num val cold U hu j inp f⟩

end Orient.Vib
