import Orient.Design.Basic
import Orient.Design.Taylor

noncomputable section
open LJ LJ.Local Set Filter
namespace Orient.Concrete

lemma tree_nonneg {k l : ℕ} (p : Option Period) (x : Fin k → Plane) (o : Fin l → Op k) :
    0 ≤ tree p x o := by
  unfold tree
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · exact Finset.prod_nonneg fun _ _ => by split <;> positivity
  exact le_rfl

-- (8.4) the first-order total estimate follows from the increment.
lemma first_total {η L u d : ℝ} {U V : Correction}
    (ur : Regular η L U) (vr : Regular η L V)
    (old : opBound η L U 1 u false) (inc : opBound η L (V-U) 1 d false) :
    opBound η L V 1 (u+d) false := by
  intro p hp k x σ o ho
  cases p with
  | none => contradiction
  | some p =>
    let m := fun W => mixed (List.ofFn o) (sector p W σ) x Finset.univ
    have eq : m (V-U) = m V - m U := by
      unfold m
      rw [List.ofFn_succ,List.ofFn_zero]
      obtain ⟨i,_|a⟩ := o 0
      · simp only [mixed,sector,Pi.sub_apply]
        ring
      have h {W : Correction} (r : Regular η L W) :
          DifferentiableAt ℝ ((fun y => sector p W σ y Finset.univ) ∘ line x i a) 0 := by
        apply DifferentiableAt.comp _ _ (line_smooth _ _ _ _)
        rw [line_zero]
        have g := r.2.2 p (by intro q e; cases e; exact hp) k x σ ho.1
        exact g.differentiableAt (by norm_num)
      exact deriv_sub (h vr) (h ur)
    have d' : |m (V-U)| ≤ d * tree p x o := inc p hp _ _ _ _ ho
    rw [eq] at d'
    have u' : |m U| ≤ u * tree p x o := old p hp _ _ _ _ ho
    change |m V| ≤ _
    rw [add_mul]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp d').1,(abs_le.mp d').2,
      (abs_le.mp u').1,(abs_le.mp u').2])

-- §8.3 transfer the bound with the same tree constant; no plane order seven.
lemma pass {V : Correction} {η L b B : ℝ} {k : ℕ}
    (v : Values η V) (p : Run.TorusTaylor η L V) (op : opBound η L V k b false) (le : b ≤ B) :
    opBound η L V k B (decide (k ≤ 6)) := by
  intro q hq n x σ o ho
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (tree_nonneg q x o))
  cases q with
  | some q => exact op q hq n x σ o ho
  | none =>
    have h₆ : k ≤ 6 := of_decide_eq_true hq
    apply le_of_tendsto (mixed_limit v p x σ ho.1 (List.ofFn o) (by simpa) Finset.univ).abs
    filter_upwards [large_period L,tree_limit ho] with m hm h
    rw [← h.2]
    exact op (exhaustion m) hm n x σ o h.1

variable {r : Run} {j : ℕ}

-- (8.4) only these identities for the concrete size and volume budgets are used.
structure Budgets (r : Run) (j : ℕ) : Prop where
  size : ∀ k, r.size j k = r.a.budget j
  vol : r.vol j = r.a.budget j

lemma budget_le {a : Params} (n : 0 < a.normBudget) (i : ℕ) :
    a.budget i ∈ Icc (0:ℝ) a.normBudget := by
  have e : (1/2:ℝ)^(i+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨mul_nonneg n.le (sub_nonneg.mpr e),
    mul_le_of_le_one_right n.le (sub_le_self _ (by positivity))⟩

lemma diff_budget (a : Params) (i : ℕ) :
    a.budget (i+1) = a.budget i + a.normBudget*(1/2:ℝ)^(i+2) := by
  unfold Params.budget
  rw [pow_succ _ (i+1)]
  ring

lemma base_bounds (v : r.a.Valid) (c : r.a.Cold) (b : Budgets r j) :
    1 ≤ r.B₀ j ∧ r.B₀ j ≤ 1+r.a.C*r.a.β+7*r.a.normBudget := by
  have n := v.2.2.2.2.2.2.2.2.2.2.1
  have e : (∑ k ∈ Finset.Icc 1 7, r.size j k) = 7*r.a.budget j := by
    simp [b.size]
  rw [Run.B₀,e]
  constructor <;> linarith [(budget_le n j).1,(budget_le n j).2,mul_pos c.2.1 c.1]

lemma grow_bound (v : r.a.Valid) (c : r.a.Cold) (a : Numeric r.a) (b : Budgets r j)
    {k m : ℕ} (hk : k ≤ 7) (hm : m ≤ 56) :
    r.a.C*r.a.δ j*r.B₀ j^k*(r.a.R j:ℝ)^m ∈ Icc (0:ℝ) (fee r.a j) := by
  have hb := c.1
  have hc := c.2.1
  have hd : 0 ≤ r.a.δ j := by unfold Params.δ Params.polynomial; positivity
  obtain ⟨z,u⟩ := base_bounds v c b
  have zp := zero_le_one.trans z
  have R : 1 ≤ (r.a.R j:ℝ) := by nlinarith [a.span j,Nat.cast_nonneg (α := ℝ) j]
  exact ⟨by positivity,mul_le_mul (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ z hk).trans (pow_le_pow_left₀ zp u 7)) (by positivity))
    (pow_le_pow_right₀ R hm) (by positivity)
    (mul_nonneg (by positivity) (pow_nonneg (zp.trans u) _))⟩

lemma volume_bound (v : r.a.Valid) (c : r.a.Cold) (a : Numeric r.a) (b : Budgets r j) :
    (1+r.vol j)*Real.exp (r.a.C*r.a.δ j*r.B₀ j^2*(r.a.R j:ℝ)^8)-1 ≤ r.a.budget (j+1) := by
  let x := r.a.C*r.a.δ j*r.B₀ j^2*(r.a.R j:ℝ)^8
  have hx : x ∈ Icc (0:ℝ) (fee r.a j) :=
    grow_bound v c a b (by decide : 2 ≤ 7) (by decide)
  have hn := v.2.2.2.2.2.2.2.2.2.2.1
  have s := budget_le hn j
  have h₁ : x ≤ r.a.normBudget*(1/2:ℝ)^(j+2)/4 := hx.2.trans (a.fees j).2
  have h₂ : |x| ≤ 1 := by
    rw [abs_of_nonneg hx.1]
    linarith [mul_le_of_le_one_right hn.le
      (show (1/2:ℝ)^(j+2) ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)),a.reserve]
  have e := (abs_le.mp (Real.abs_exp_sub_one_le h₂)).2
  rw [abs_of_nonneg hx.1] at e
  rw [b.vol,diff_budget]
  have q := mul_le_mul_of_nonneg_left e (show 0 ≤ 1+r.a.budget j by linarith [s.1])
  change (1+r.a.budget j)*Real.exp x-1 ≤ _
  linarith [mul_le_mul_of_nonneg_right (s.2.trans a.reserve) hx.1]

lemma closed (v : r.a.Valid) (c : r.a.Cold) (a : Numeric r.a) (b : Budgets r j)
    (input : r.Input j) (h : r.Propagated j) : r.Input (j+1) := by
  obtain ⟨e₀,e,_,start,g⟩ := h
  have reg₀ := (g 0 ⟨le_rfl,zero_le_one⟩).1
  rw [e₀] at reg₀
  obtain ⟨reg,_,one,tot,inc,vol⟩ := g 1 ⟨zero_le_one,le_rfl⟩
  rw [e] at reg one tot inc vol
  have first := first_total reg₀ reg (start 1 le_rfl (by decide)) one
  have base := uniform_jets reg₀ (fun k hk hk' => ⟨_,start k hk hk'⟩)
  have next := uniform_jets reg fun k hk hk' => by
    by_cases eq : k = 1
    · subst k; exact ⟨_,first⟩
    exact ⟨_,tot k (by omega) hk'⟩
  have p := next.taylor (r.a.radius j)
  have q := (next.sub base).taylor (r.a.radius j)
  have lim := values reg vol
  have old := input.1 j le_rfl
  have sub := values_sub lim (values old.1 old.2.1)
  constructor
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl'|h'
    · subst i
      rw [Params.minL]
      refine ⟨reg,?_,?_⟩
      · intro u hu z s hs k x σ o hx hsep
        exact (vol u hu z s hs k x σ o hx hsep).trans
          (div_le_div_of_nonneg_right (volume_bound v c a b) (by positivity))
      intro k hk hk'
      have hn := v.2.2.2.2.2.2.2.2.2.2.1
      by_cases eq : k = 1
      · subst k
        refine pass lim p first ?_
        rw [b.size,diff_budget]
        have f := (grow_bound v c a b (by decide : 1 ≤ 7) (by decide : 0 ≤ 56)).2
        rw [pow_one,pow_zero,mul_one] at f
        linarith [(a.fees j).2,show 0 ≤ r.a.normBudget*(1/2:ℝ)^(j+2) by positivity]
      refine pass lim p (tot k (by omega) hk') ?_
      rw [b.size,diff_budget]
      have hg : r.grow j k ≤ fee r.a j := (grow_bound v c a b hk' (by omega : 8*k ≤ 56)).2
      linarith [(a.fees j).2,show 0 ≤ r.a.normBudget*(1/2:ℝ)^(j+2) by positivity]
    · exact input.1 i (Nat.le_of_lt_succ h')
  intro i hi k hk hk'
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
  · subst i
    have d : decide (k ≤ 6) = true := decide_eq_true hk'
    by_cases e₁ : k = 1
    · subst k
      have f := (grow_bound v c a b (by decide : 1 ≤ 7) (by decide : 0 ≤ 56)).2
      rw [pow_one,pow_zero,mul_one] at f
      exact pass sub q one (f.trans (a.fees j).1)
    have f : r.grow j k ≤ fee r.a j := (grow_bound v c a b (by omega : k ≤ 7)
      (by omega : 8*k ≤ 56)).2
    have t := pass sub q (inc k (by omega) hk') (f.trans (a.fees j).1)
    rw [d] at t
    exact t
  exact input.2 i lt k hk hk'

end Orient.Concrete

namespace Orient
theorem closure : Closure D := by
  exact fun _ ha hv hc _ _ j h g =>
    Concrete.closed hv hc ha ⟨fun _ => rfl,rfl⟩ h (g j le_rfl).2
end Orient
