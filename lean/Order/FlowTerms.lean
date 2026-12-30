import Order.FlowFactor
import Order.FlowApply

/-! The full source estimate at one centre and one labelled change. An
unexpanded seventh operation can occur only on the full exterior. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

set_option maxHeartbeats 900000 in
theorem flow_terms (w : Window) {P : ℝ} (pn : 1 ≤ P) (product : productEstimate P) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → ∀ p : Period, a.radius j ≤ p.L →
    let r := run a U
    ∀ t ∈ Icc (0:ℝ) 1, working r j p t → termBound r j p t (2^7*P) := by
  filter_upwards [flow_density w,flow_factor w,flow_exponent w,sector_evolution w,
    Swap.local_scale w] with a smooth split bound evo sc
  intro n v c U hu j hi p hp r t ht work z hz k x σ hx col l hl lo len i q
  have bn : 1 ≤ r.B₀ j := (base_bounds (r := r) (j := j) v c ⟨fun _ => rfl,rfl⟩).1
  have rn : 1 ≤ (r.a.R j:ℝ) := (Swap.period_bounds n sc hp).1
  have wn := cover_nn r j p t z x σ l i (cloud q)
  obtain ⟨_,K,nn,terms⟩ := smooth n v c U hu j hi p hp t ht
  have sol := (evo n v c U hu j hi).1
  have sm := term_smooth v.2.2.1 hx col nn terms i (z,q)
  refine charge_entry bn rn hz hx hl lo len sm pn wn ?_
  intro I miss m sub keep D sign hd sgn top
  let F := farSet r j p z x l
  let W := cover r j p t z x σ l i (cloud q)
  let f := cutTerm r j p t x σ i (z,q) I F
  let g := coeffAt r j p t x σ i z (cloud q) I
  change sign * mixed m f x Finset.univ ≤ P * W * (allowance r j p z l.length x m + D)
  have h := split n v c U hu j hi p hp z hz t ht k x σ hx col i q l hl len I F miss
    (Finset.filter_subset ..) (fun _ h => (Finset.mem_filter.mp h).2)
  have mlen := sub.length_le.trans len
  rcases h with ⟨_,zero⟩|⟨pos,J,_,region,sg,eq,cost⟩
  · have e : mixed m f x Finset.univ = 0 := zero m mlen _
    rw [e,mul_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans pn) wn)
      (add_nonneg (allowance_nn bn p z _ x _) hd)
  let u := changeLog r j p t σ I J F (cloud q)
  obtain ⟨su,rule⟩ := bound n v c U hu j hi sol p hp t ht work z hz k x σ hx I J F (cloud q) region
  refine sliced_product (g := g) (u := u) bn rn hz len sub pn product wn hd sgn pos sg su eq
    cost ?_ ?_
  · intro b sb pos' small A
    have le := sb.length_le.trans mlen
    exact within_allowance r j p z x l.length (List.length_pos_iff.mp pos')
      ((rule b (hl.sub (sb.trans sub)) pos' le (keep.sub sb)).1 (.inl small) A)
  intro pm
  obtain ⟨usual,highest⟩ := rule m (hl.sub sub) pm mlen keep
  by_cases branch : m.length ≤ 6 ∨ ∃ o ∈ m, ¬ outer r j p z x o.1
  · exact (sign_le sgn).trans ((within_allowance r j p z x l.length
      (List.length_pos_iff.mp pm) (usual branch Finset.univ)).trans (le_add_of_nonneg_right hd))
  push Not at branch
  have seven : m.length = 7 := by omega
  obtain ⟨full,S,sn,op,dd⟩ := top seven
  have high := highest seven full branch.2 S sn op sign sgn
  have nl := sub.length_le
  rw [dd,allowance,ite_eq_right (List.length_pos_iff.mp pm),ite_eq_right (show l.length ≠ 1 by omega),
    add_comm]
  exact high

end Orient.Evo.Flow
