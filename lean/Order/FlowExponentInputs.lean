import Order.FlowExponentSmooth
import Order.FlowExponentGeometry
import Orient.Design.Closure

/-! Uniform budgets for the two contributions to the changing exponent.
Only the pair potential has an eighth-order insertion estimate. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow.Exponent
open Concrete Thin

def GasFee (a : Params) :=
  ∃ C : ℝ, C ≤ a.C ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 8 →
    opBound a.η (10+a.η) (gasEnergy a.w) n C false

lemma gas_fee (w : Window) : ∀ᶠ a in table w, GasFee a := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨C,_,op⟩ := gas_insertion w (show 0 < η from hη)
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 23 < 26) C] with h hc
  exact .of_forall fun β t _ => ⟨C,hc.le,op⟩

variable {r : Run} {j : ℕ} {p : Period} {t : ℝ}

structure Bounds (r : Run) (j : ℕ) (p : Period) (t : ℝ) : Prop where
  sc : Scale r j p
  gs : Smooth r p (gas r)
  vs : Smooth r p (r.flow j t)
  go : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → periodOp r p (gas r) n (2*r.B₀ j)
  vo : ∀ n : ℕ, 1 ≤ n → n ≤ 7 → periodOp r p (r.flow j t) n (2*r.B₀ j)

private lemma base_gas (v : r.a.Valid) (b : Budgets r j) :
    r.a.C * r.a.β ≤ r.B₀ j := by
  rw [Run.B₀]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) ?_
  exact Finset.sum_nonneg fun i _ => by
    rw [b.size]
    exact (budget_le v.2.2.2.2.2.2.2.2.2.2.1 _).1

private lemma flow_size (num : Numeric r.a) (v : r.a.Valid) (c : r.a.Cold)
    (b : Budgets r j) {n : ℕ} (hi : n ≤ 7) :
    r.size j n + 2 * expense r j n ≤ 2*r.B₀ j := by
  have fe : fee r.a j ≤ 1/4 := by
    have h := mul_le_mul num.reserve
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j+2))
      (by positivity) zero_le_one
    linarith only [h,(num.fees j).2]
  have ex : expense r j n ≤ fee r.a j := by
    rw [expense]
    split
    · simpa only [pow_one,pow_zero,mul_one] using
        (grow_bound v c num b (by decide : 1 ≤ 7) (by decide : 0 ≤ 56)).2
    exact (grow_bound v c num b hi (by omega : 8*n ≤ 56)).2
  have sb := (budget_le v.2.2.2.2.2.2.2.2.2.2.1 j).2.trans num.reserve
  rw [b.size]
  linarith only [sb,fe,ex,(base_bounds v c b).1]

private lemma gas_op (c : r.a.Cold) (gf : GasFee r.a) (large : 10+r.a.η ≤ p.L)
    (base : 1 ≤ r.B₀ j) (budget : r.a.C*r.a.β ≤ r.B₀ j)
    (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 8) : periodOp r p (gas r) n (2*r.B₀ j) := by
  obtain ⟨C,le,op⟩ := gf
  intro k x σ o ok
  have h := op n lo hi p large k x σ o ok
  change |mixed (List.ofFn o) (fun y B => -r.a.β * sector p (gasEnergy r.a.w) σ y B)
    x Finset.univ| ≤ _
  rw [MixedExp.scale,abs_mul,abs_neg,abs_of_pos c.1]
  refine (mul_le_mul_of_nonneg_left h c.1.le).trans ?_
  rw [← mul_assoc,mul_comm r.a.β]
  refine mul_le_mul_of_nonneg_right ?_ (Concrete.tree_nonneg _ _ _)
  exact (mul_le_mul_of_nonneg_right le c.1.le).trans (budget.trans (by linarith))

theorem inputs {a : Params} {U : Correction}
    (num : Numeric a) (v : a.Valid) (c : a.Cold) (locality : Swap.LocalScale a)
    (gf : GasFee a) (hu : a.Thin U) (sol : solves (run a U) j ((run a U).flow j))
    (hp : a.radius j ≤ p.L) (ht : t ∈ Icc (0:ℝ) 1) (work : working (run a U) j p t) :
    Bounds (run a U) j p t := by
  let r := run a U
  have b : Budgets r j := ⟨fun _ => rfl,rfl⟩
  have bn := (base_bounds v c b).1
  obtain ⟨one,_,_,far,_⟩ := Swap.period_bounds num locality hp
  have large : 10+a.η ≤ p.L := by
    linarith only [far,one,locality.2.1,mul_le_mul_of_nonneg_right (Swap.K_large a)
      (Nat.cast_nonneg (a.R j) : 0 ≤ (a.R j:ℝ))]
  change Bounds r j p t
  refine ⟨⟨v.2.2.1,bn,one,far⟩,?_,?_,gas_op c gf large bn (base_gas v b),?_⟩
  · obtain ⟨_,_,reg,_⟩ := gas_energy a.w v.2.2.1
    intro k y τ hy
    have sm : ContDiffAt ℝ 7 (fun w => sector p (gasEnergy a.w) τ w Finset.univ) y :=
      reg.2.2 p (by rintro _ e; cases e; exact large) k y τ hy
    exact contDiffAt_const.mul sm
  · intro k y τ hy
    exact torus_smooth hu (by have := num.base; omega) ⟨_,sol⟩ ht hp y τ hy
  intro n lo hi k x σ o ok
  exact (work.2 n lo hi k x σ o ok).trans
    (mul_le_mul_of_nonneg_right (flow_size num v c b hi) (Concrete.tree_nonneg _ _ _))

end Orient.Evo.Flow.Exponent
