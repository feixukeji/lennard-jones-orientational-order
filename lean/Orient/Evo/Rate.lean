import Orient.Evo.Changes
import Orient.Evo.Linear

/-! Evolving incoming rate. A telescoping estimate on the changed particles
keeps the bound independent of the volume at every intermediate time. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory Filter
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

lemma union_increment {η L b : ℝ} {V : Correction} {p : Period} (hp : L ≤ p.L)
    (h : opBound η L V 1 b false) (hb : 0 ≤ b) (C A : Cloud)
    (hx : separated p η (C ∪ A)) (d : ∀ x ∈ C ∪ A, x.1 ∈ p.domain) :
    |V p (C ∪ A)-V p C| ≤ A.card * b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hA ih =>
    rw [Finset.union_insert] at d hx ⊢
    have g := ih (fun u hu v hv => hx u (Finset.mem_insert_of_mem hu)
      v (Finset.mem_insert_of_mem hv)) (fun u hu => d u (Finset.mem_insert_of_mem hu))
    rw [Finset.card_insert_of_notMem hA,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases a : x ∈ C ∪ A
    · rw [Finset.insert_eq_of_mem a]
      exact g.trans (le_add_of_nonneg_right hb)
    have e := insertion_bound hp h hx d (Finset.mem_insert_self x (C ∪ A))
    rw [Finset.erase_insert a] at e
    exact (abs_sub_le _ (V p (C ∪ A)) _).trans ((add_le_add e g).trans_eq (add_comm _ _))

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {t : ℝ}

lemma fee_change (v : r.a.Valid) (c : r.a.Cold) (a : Numeric r.a) (b : Budgets r j) :
    let L := r.a.C*r.a.δ j*r.B₀ j
    0 ≤ L ∧ r.a.C*(r.a.R j:ℝ)^2 * L ≤ 1 := by
  intro L
  obtain ⟨h,u⟩ := base_bounds v c b
  have k := c.2.1
  have d : 0 ≤ r.a.δ j := by
    have := c.1
    unfold Params.δ Params.polynomial
    positivity
  have q : r.a.C ≤ r.B₀ j := by
    have s : 0 ≤ ∑ i ∈ Finset.Icc 1 7, r.size j i := by
      refine Finset.sum_nonneg fun i _ => ?_
      rw [b.size]
      exact (budget_le v.2.2.2.2.2.2.2.2.2.2.1 j).1
    unfold Run.B₀
    linarith [le_mul_of_one_le_right k.le (by linarith [a.cold,a.big] : 1 ≤ r.a.β)]
  have lp : 0 ≤ L := mul_nonneg (mul_nonneg k.le d) (zero_le_one.trans h)
  have l := mul_le_mul_of_nonneg_right q (mul_nonneg (sq_nonneg (r.a.R j:ℝ)) lp)
  have f := (grow_bound v c a b (by decide : 2 ≤ 7) (by decide : 2 ≤ 56)).2
  have nn := v.2.2.2.2.2.2.2.2.2.2.1
  have small := mul_le_of_le_one_right nn.le
    (show (1/2:ℝ)^(j+2) ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨lp,?_⟩
  unfold L at *
  linarith [(a.fees j).2,a.reserve]

lemma incoming_evolving (v : r.a.Valid) (c : r.a.Cold) (a : Numeric r.a) (b : Budgets r j)
    (hc : Central r j p) (hi : r.Inflow j) (g : r.Propagated j) (size : ChangeSize r)
    (hp : r.a.radius j ≤ p.L) (hx : r.sectorOK j p X) (ht : t ∈ Icc (0:ℝ) 1)
    {z : Plane} (hz : z ∈ p.domain) :
    r.incoming j p z t X [] (r.flow j t) ≤ ENNReal.ofReal (Real.exp 1 * r.a.δ j) := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi p hp z hz t ht X hx [] (by simp)
    (by simp)) (by positivity))
  unfold Run.incoming
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun D hD => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ?_
  rw [← integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  apply integrate_mono
  intro A ha
  simp only [Run.partials]
  by_cases e : r.coeff j p z t (X \ D) D f A id = 0
  · simp [e]
  have y := support hc hx ha e
  let C := X \ D
  have sub := Finset.mem_powerset.mp hD
  have ex : C ∪ D = X := Finset.sdiff_union_of_subset sub
  have movC : Run.move p id C = C :=
    p.move_id fun x h => (hx.2 x (Finset.mem_sdiff.mp h).1).1
  have movD : Run.move p id D = D := p.move_id fun x h => (hx.2 x (sub h)).1
  change r.coeff j p z t C D f A id ≠ 0 at e
  simp only [Run.coeff,movC,movD] at e
  split at e
  case isFalse => contradiction
  simp only [mul_ne_zero_iff] at e
  have n := size j p _ A D e.1.1.1.1.2 e.1.1.2
  let V := r.flow j t-r.U j
  have op := (g.2.2.2.2 t ht).2.2.1
  obtain ⟨lp,small⟩ := fee_change v c a b
  have u := union_increment hp op lp C A y.1 (fun x h => (y.2 x h).1)
  have w := union_increment hp op lp C D (ex.symm ▸ hx.1)
    (fun x h => (hx.2 x (ex ▸ h)).1)
  rw [ex] at w
  have l : V p (C ∪ A)-V p X ≤ 1 := by
    have s := (mul_le_mul_of_nonneg_right n lp).trans small
    rw [add_mul] at s
    exact (le_abs_self _).trans ((abs_sub_le _ (V p C) _).trans
      ((add_le_add u ((abs_sub_comm _ _).le.trans w)).trans s))
  simp only [V,C,Pi.sub_apply] at l
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_left_comm,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _))

theorem rate_evolving (v : r.a.Valid) (c : r.a.Cold) (a : Numeric r.a) (b : Budgets r j)
    (big : 3 ≤ r.a.C) (hc : Central r j p) (hi : r.Inflow j) (g : r.Propagated j)
    (size : ChangeSize r) (hp : r.a.radius j ≤ p.L) (hx : r.sectorOK j p X)
    (ht : t ∈ Icc (0:ℝ) 1) :
    rate r j p X t (r.flow j t) ≤ r.a.C*r.a.δ j*p.area/(r.a.R j:ℝ)^2 := by
  have d : 0 ≤ r.a.δ j := by
    have := c.1
    have := c.2.1
    unfold Params.δ Params.polynomial
    positivity
  rw [rate,← p.domain_real]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) (sq_nonneg _)
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const p.domain_lt_top
  intro z hz
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (incoming_evolving v c a b hc hi g size hp hx ht hz)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_one_lt_three.le.trans big) d)

end Orient.Evo
