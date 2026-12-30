import Order.FlowBootstrapDefs

/-! Uniform positivity of the tree weight at fixed period. The same
lower bound works for every number of particles and all orders 1 to 7. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.FlowBootstrap
open Concrete

private lemma distance_bound (p : Period) (x y : Plane) :
    sepDist p x y ≤ ‖p.shift (1,0)‖ + ‖p.shift (0,1)‖ := by
  obtain ⟨mem, v, eq⟩ := p.wrap_spec (x-y)
  have e : x-y+p.shift (-v) = p.wrap (x-y) := by
    rw [p.shift_neg, ← sub_eq_add_neg]
    exact sub_eq_of_eq_add eq
  refine (p.sep_le x y (-v)).trans ?_
  rw [e]
  exact mem_closedBall_zero_iff.mp (Swap.domain_ball p mem)

theorem tree_lower (p : Period) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
      ∀ k (x : Fin k → Plane) (o : Fin n → Op k), d ≤ tree p x o := by
  let R := ‖p.shift (1,0)‖ + ‖p.shift (0,1)‖
  let q := ((1+R)^6)⁻¹
  have nn : 0 ≤ R := by unfold R; positivity
  have pos : 0 < q := by unfold q; positivity
  have le : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right nn))
  have edge (x y : Plane) : q ≤ ((1+sepDist p x y)^6)⁻¹ := by
    have nonneg : 0 ≤ sepDist p x y := Real.iInf_nonneg fun _ => norm_nonneg _
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (distance_bound p x y) 1) _)
  refine ⟨q^7, pow_pos pos _, fun n hn hn' k x o => ?_⟩
  let root : Fin n := ⟨0, hn⟩
  let star : Fin n → Fin n := fun _ => root
  have valid : ∀ i, (i.val = 0 → star i = i) ∧ (star^[n] i).val = 0 := by
    intro i
    refine ⟨fun h => Fin.ext h.symm, ?_⟩
    have hit (m : ℕ) : (star^[m+1] i).val = 0 := by
      rw [Function.iterate_succ_apply']
    simpa only [Nat.sub_add_cancel hn] using hit (n-1)
  unfold tree
  refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ star))
  · rw [ite_eq_left valid]
    refine (pow_le_pow_of_le_one pos.le le hn').trans ?_
    calc
      q^n = ∏ _i : Fin n, q := by simp
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => pos.le) fun i _ => ?_
        split
        · exact le
        exact edge _ _
  intro f _
  split
  · exact Finset.prod_nonneg fun _ _ => by split <;> positivity
  exact le_rfl

lemma expense_pos {a : Params} {U : Correction} (num : Numeric a) (v : a.Valid)
    (c : a.Cold) (j n : ℕ) : 0 < expense (run a U) j n := by
  let r := run a U
  have b : Budgets r j := ⟨fun _ => rfl, rfl⟩
  have h : 0 < r.B₀ j := zero_lt_one.trans_le (base_bounds v c b).1
  have hc : 0 < r.a.C := c.2.1
  have hb : 0 < r.a.β := c.1
  have hd : 0 < r.a.δ j := by unfold Params.δ Params.polynomial; positivity
  have hr : 0 < (r.a.R j:ℝ) := by
    change 0 < (a.R j:ℝ)
    nlinarith [num.span j, Nat.cast_nonneg (α := ℝ) j]
  change 0 < expense r j n
  unfold expense Run.grow
  split <;> positivity

end Orient.Evo.FlowBootstrap
