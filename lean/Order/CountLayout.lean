import Order.SelectionCode
import Orient.Rigid

/-! Counting the discrete data up to the transitions and the fine means.
This part of the alphabet uses neither the deviation term in the budget
nor the logarithmic charge for the prescribed precision. -/
noncomputable section
open LJ Set Real Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def layoutBudget (a : Params) :=
  8 + layoutCost a + (pinCost a + 2)*(1+geom a)

private lemma constants (w : Window) :
    ∀ᶠ a in table w, 256*layoutBudget a ≤ a.geometryBound := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  have big := after (by decide : 15 < 26)
    (fun h => 256 * layoutBudget (sample w q η L Ct ct h 0 0)) (by
      intro h j hj x
      simp only [layoutBudget,layoutCost,pinCost,grid,gridSize,limit,predGrid,prec,Code.threshold,
        geom,sample,settings,Function.update_of_ne (by omega : 1 ≠ j),
        Function.update_of_ne (by omega : 5 ≠ j),Function.update_of_ne (by omega : 6 ≠ j)])
  filter_upwards [big] with h e
  exact .of_forall fun _ _ _ => e.le

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud}

private lemma setup_bound (R : Ready r j) (hx : r.admissible j p X) :
    ((fixed r j p X).card:ℝ) ≤ (1+geom r.a) * W r j p X := by
  let d := failed p (r.spacing j) (r.a.tol j) X
  have old : d + ((selections r j p X).card:ℝ) ≤ W r j p X :=
    (encode r 1 j p X).W_lower d
  have h := fixed_count hx R.valid.2.2.1
  have l := spacing_pos hx
  have g : (4*((3*r.a.buffer+21)*r.spacing j)/r.a.η+5)^2 ≤ geom r.a := by
    have η := R.valid.2.2.1
    unfold geom
    have u : r.spacing j ≤ Gen.spacing r.a.w.m r.a.w.n := R.spacing
    gcongr
  have nn : 0 ≤ geom r.a := sq_nonneg _
  have a : (d:ℝ) ≤ W r j p X :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans old
  exact h.trans ((add_le_add ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans old)
    (mul_le_mul a g (sq_nonneg _) ((Nat.cast_nonneg d).trans a))).trans_eq (by ring))

private lemma price_le (R : Ready r j) (hx : r.admissible j p X)
    {n : ℕ} (le : 1 + ((encode r 1 j p X).occupied p (r.a.M j):ℝ) + W r j p X ≤ n) :
    3 + (layoutCost r.a+1) * (encode r 1 j p X).occupied p (r.a.M j) +
      (pinCost r.a+2)*(fixed r j p X).card + 2*W r j p X ≤ layoutBudget r.a*n := by
  have d : 0 ≤ W r j p X :=
    le_trans (by positivity) ((encode r 1 j p X).W_lower (failed p (r.spacing j) (r.a.tol j) X))
  have l : 0 ≤ layoutCost r.a := by unfold layoutCost; positivity
  have t : 0 ≤ pinCost r.a := by unfold pinCost; positivity
  have k : 0 ≤ geom r.a := sq_nonneg _
  have u := Nat.cast_nonneg (α := ℝ) ((encode r 1 j p X).occupied p (r.a.M j))
  have w : W r j p X ≤ n := by linarith only [le,u]
  have b := (setup_bound R hx).trans (mul_le_mul_of_nonneg_left w (by linarith))
  unfold layoutBudget
  linarith only [le,d,u,mul_le_mul_of_nonneg_left b (show 0 ≤ pinCost r.a+2 by linarith),
    mul_le_mul_of_nonneg_left le l,mul_nonneg l d,l]

lemma binary_count {n m : ℕ} {G C : ℝ} (hg : 256*C ≤ G)
    (hc : 1 ≤ C) (hn : 1 ≤ (n:ℝ)) (size : m * exp (-(C*n)) ≤ 1) :
    (m:ℝ) ≤ 2^⌊G/64*n⌋₊ := by
  rw [exp_neg,← div_eq_mul_inv,div_le_one (by positivity)] at size
  refine size.trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_exp,log_pow]
  have l := Nat.lt_floor_add_one (G/64*n)
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) ⌊G/64*n⌋₊)
  linarith only [a,l,mul_le_mul hc hn zero_le_one (by linarith),
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) n)]

/-- The same bound holds for every finite set of different layouts
and selection tables with a prescribed upper bound on the charges. -/
theorem count_layout : Uniform D fun r _ => ∀ j, r.Spaced j →
    ∀ p (n : ℕ) (T : Finset Cloud),
      (∀ X ∈ T, r.admissible j p X ∧
        1 + ((encode r 1 j p X).occupied p (r.a.M j):ℝ) + W r j p X ≤ n) →
      InjOn (fun X => (pinLayout r j p X,marks r j p X)) ↑T →
      (T.card:ℝ) ≤ 2^⌊r.a.geometryBound/64*n⌋₊ := by
  intro w
  filter_upwards [constants w,interior Rigid.charts w,atlas_ok w,predictions w,
    fine_enough w one_pos one_pos] with a g int ax pr fine
  intro ha hv hc U hu j sp p n T h sep
  let r := run a U
  have R : Ready r j := ⟨hv,sp,int,rfl,rfl⟩
  have adm (x : T) : r.admissible j p x.val := (h _ x.property).1
  have count := selection_capacity (F := fun x : T => x.val) R adm
    (fun x => ax hv r rfl j p x.val (adm x)) (fun x => pr hv r rfl j p x.val (adm x))
    fine.1 fine.2.1 1 Finset.univ (fun x _ y _ e => Subtype.ext (sep x.property y.property e))
  rcases T.eq_empty_or_nonempty with e | ⟨X,m⟩
  · rw [e,Finset.card_empty,Nat.cast_zero]; positivity
  have k : 1 ≤ layoutBudget r.a := by
    have h₁ : 0 ≤ layoutCost r.a := by unfold layoutCost; positivity
    have h₂ : 0 ≤ pinCost r.a := by unfold pinCost; positivity
    have h₃ : 0 ≤ geom r.a := sq_nonneg _
    unfold layoutBudget
    linarith [show 0 ≤ (pinCost r.a+2)*(1+geom r.a) by positivity]
  have z : 0 ≤ W r j p X :=
    le_trans (by positivity) ((encode r 1 j p X).W_lower (failed p (r.spacing j) (r.a.tol j) X))
  refine binary_count g k (le_trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right z)) (h X m).2) ?_
  have s : ∑ _ : T, exp (-(layoutBudget a*n)) ≤ 1 := by
    refine (Finset.sum_le_sum ?_).trans count
    exact fun x _ => exp_le_exp.mpr (neg_le_neg (price_le R (adm x) (h _ x.property).2))
  simpa using s

end Orient.Rec.Fibre
