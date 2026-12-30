import Order.Propagation
import Order.Thinning
import Order.Dynamics
import Order.Transfer
import Orient.Evo.Lower
import Orient.Design.Calibration

/-! Closing the iteration. All the stage bounds use one tail of Table 1.
The sequence of reference periods is chosen before the square size. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
namespace Orient
open Concrete

lemma initial_input {a : Params} {U : Correction} (v : a.Valid) (hu : a.Thin U) :
    (run a U).Input 0 := by
  refine ⟨fun i hi => ?_,fun i hi => by omega⟩
  obtain rfl : i = 0 := by omega
  change small a.η a.Linit (a.budget 0) U
  have le : a.Cthin * Real.exp (-a.cthin*a.β) ≤ a.budget 0 :=
    v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨reg,vol,op⟩ := hu.1
  refine ⟨reg,?_,?_⟩
  · intro p hp z s hs k x σ o hx sep
    exact (vol p hp z s hs k x σ o hx sep).trans (div_le_div_of_nonneg_right le (by positivity))
  intro k hk h7 p hp l x σ o ok
  exact (op k hk h7 p hp l x σ o ok).trans
    (mul_le_mul_of_nonneg_right le (tree_nonneg _ _ _))

theorem all_inputs : Uniform D fun r _ => ∀ j, r.Input j := by
  intro w
  filter_upwards [lemma82 w] with a prop
  intro n v c U hu j
  let r := run a U
  change r.Input j
  induction j with
  | zero => exact initial_input v hu
  | succ j ih =>
    exact closed v c n ⟨fun _ => rfl,rfl⟩ ih (prop n v c U hu j ih)

theorem all_stages : Uniform D fun r _ => ∀ j,
    r.Spaced j ∧ ∀ p, r.reference j p → r.Coupling j p ∧ r.Few j p := by
  intro w
  filter_upwards [all_inputs w,Vib.free_uniform w,proposition51 w,four_integrals w,
    proposition71 w,lemma81 w,lemma82 w,dynamics w,partitionLower brascampLieb w]
    with a inputs free rare four ratio inflow prop dyn lower
  intro n v c U hu j
  let r := run a U
  have h : ∀ i, r.Input i := inputs n v c U hu
  obtain ⟨energy,sp⟩ := free n v c U hu j (h j)
  refine ⟨sp,fun p hp => ?_⟩
  obtain ⟨law,jump⟩ := dyn n v c U hu j (h j) sp (gates v hu j)
    (fun i _ => ⟨gates v hu i,four n v c U hu i (h i),ratio n v c U hu i (h i),
      inflow n v c U hu i (h i),prop n v c U hu i (h i)⟩) p hp
  have lo := lower n v c U hu j (h j) sp (gates v hu j) energy p hp
  exact ⟨law,few_changes c hp law (rare n v c U hu j (h j)) lo jump⟩

theorem stage_sequence : Uniform D fun r _ =>
    ∃ (p : ℕ → Period) (bad : ℕ → ℝ), Tendsto (fun j => (p j).L) atTop atTop ∧
      Tendsto bad atTop (𝓝 0) ∧ ∀ s : ℕ, 0 < s → ∀ᶠ j in atTop,
        let P := (p j).gas r.a.w.m r.a.w.n r.a.β r.a.μ
        loss r.a.ℓ r.a.q s P ≤ r.a.C * ((∫ S, errorSq r.a.ℓ r.a.q S ∂P) + 1/r.a.β + bad j) := by
  intro w
  filter_upwards [all_stages w,squareTransfer rigidity Rigid.charts w] with a stages transfer
  intro n v c U hu
  let r := run a U
  have done := stages n v c U hu
  have cold : r.a.Cold := c
  have ge (j : ℕ) : (j:ℝ)+1 ≤ r.a.M j * r.spacing j :=
    cold.2.2.2.2.2.2.2.2.2 j _ (((done j).1.1 j le_rfl).1)
  let p := fun j => (⟨r.a.M j * r.spacing j,0,lt_of_lt_of_le (by positivity) (ge j)⟩ : Period)
  have hp (j) : r.reference j (p j) := rfl
  have ends (j) : r.Coupling j (p j) ∧ r.Few j (p j) := (done j).2 _ (hp j)
  refine ⟨p,fun j => r.probBad j (p j),?_,?_,?_⟩
  · exact tendsto_atTop_mono (fun j => le_trans (le_add_of_nonneg_right zero_le_one) (ge j))
      tendsto_natCast_atTop_atTop
  · have lt : Real.exp (-r.a.c₂*r.a.β/2) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr cold.2.2.2.1) cold.1) (by norm_num))
    exact squeeze_zero (fun _ => measureReal_nonneg) (fun j => (ends j).2.2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le lt)
  intro s hs
  filter_upwards [transfer n v c U hu s hs] with j hj
  exact hj (done j).1 _ (hp j) (ends j).1 (ends j).2

theorem finite_order : FiniteOrder := by
  intro w
  have h := table_iff.mp ((calibration w).and (stage_sequence w))
  obtain ⟨q₀,hq₀,H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  refine ⟨q₀,hq₀,fun q hq hq' => ?_⟩
  obtain ⟨η₀,hη₀,hthin⟩ := thinning w
  obtain ⟨e,he,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (H (show q ∈ Ioc 0 q₀ from ⟨hq,hq'⟩))
  let η := min e η₀
  have hη : 0 < η := lt_min he hη₀
  obtain ⟨L,Ct,ct,B,hL,hCt,hct,hB,init⟩ := hthin η hη (min_le_right _ _)
  have hs' := hs (show η ∈ Ioc 0 e from ⟨hη,min_le_left _ _⟩)
  obtain ⟨v,hC,hv⟩ := knobs_exists ((knobs_large (by decide : 23 < 26) 0).and
    (hs' L hL Ct hCt ct hct))
  obtain ⟨β₀,hβ₀⟩ := eventually_atTop.mp hv
  refine ⟨v 23,max B β₀,hC,lt_max_of_lt_left hB,fun β hβ t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hβ
  obtain ⟨U,hU⟩ := init β h₁ _ ht.2
  obtain ⟨⟨ha,hval,hcold⟩,finish⟩ := hβ₀ β h₂ t ht
  exact finish ha hval hcold U hU

end Orient
