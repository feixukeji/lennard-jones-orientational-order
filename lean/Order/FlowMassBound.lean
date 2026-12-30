import Order.FlowMassDefs

/-! The first increment is needed at just one period. On the support of
any coefficient derivative the original change-size estimate still applies. -/
noncomputable section
open LJ Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Flow.Mass
open Concrete Swap.Jet

variable {r : Run} {j : ℕ} {p : Period} {t : ℝ} {z : Plane} {Y D A : Cloud} {l : Swap.Word}

lemma partial_off (b : coefficientBounds r j p) (hy : r.sectorOK j p Y)
    (sub : D ⊆ Y) (f : r.labels j (Y \ D)) (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (len : l.length ≤ 8) (mem : ∀ o ∈ l, Allowed Y o)
    (off : r.coeff j p z t (Y \ D) D f.val A id = 0) :
    Run.partials l (r.coeff j p z t (Y \ D) D f.val A) id = 0 := by
  obtain ⟨_,_,h⟩ := b
  have e := Finset.sdiff_union_of_subset sub
  have ok : r.sectorOK j p (Y \ D ∪ D) := by rwa [e]
  have zero := (h _ _ ok Finset.sdiff_disjoint z hz f A t ht).2.2.1 off t ht
  exact abs_nonpos_iff.mp (zero.here.words l len (by rwa [e])).1

lemma period_increment {η b : ℝ} {V : Correction} (hb : 0 ≤ b)
    (h : ∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (o : Fin 1 → Op k), allowed η p x o →
      |mixed (List.ofFn o) (sector p V σ) x Finset.univ| ≤ b * tree p x o)
    (C A : Cloud) (hs : separated p η (C ∪ A)) (dom : ∀ x ∈ C ∪ A, x.1 ∈ p.domain) :
    |V p (C ∪ A) - V p C| ≤ A.card * b := by
  -- Extend by zero at other periods to use the finite insertion telescope.
  let W : Correction := fun q => if q = some p then V p else 0
  have op : opBound η p.L W 1 b false := by
    intro q _ k x σ o ho
    by_cases e : q = some p
    · subst q
      rw [show sector p W σ = sector p V σ by funext y I; simp [sector,W]]
      exact h k x σ o ho
    have zero : sector q W σ = fun _ _ => 0 := by
      funext y I
      simp [sector,W,e]
    rw [zero,List.ofFn_succ,List.ofFn_zero]
    obtain ⟨i,_|d⟩ := o 0 <;> simpa [mixed] using mul_nonneg hb (tree_nonneg q x o)
  simpa only [W,ite_true] using union_increment (p := p) le_rfl op hb C A hs dom

def First (r : Run) (j : ℕ) (p : Period) (t : ℝ) :=
  ∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (o : Fin 1 → Op k), allowed r.a.η p x o →
    |mixed (List.ofFn o) (sector p (r.flow j t - r.U j) σ) x Finset.univ| ≤
      2*(r.a.C*r.a.δ j*r.B₀ j) * tree p x o

lemma change_le (n : Numeric r.a) (v : r.a.Valid) (c : r.a.Cold) (b : Budgets r j)
    (hc : Central r j p) (sz : ChangeSize r) (first : First r j p t)
    (hy : r.sectorOK j p Y) (sub : D ⊆ Y) (f : r.labels j (Y \ D))
    (col : ∀ x ∈ A, ∀ k ∈ x.2, k < r.a.topBit j+1)
    (on' : r.coeff j p z t (Y \ D) D f.val A id ≠ 0) :
    let V := r.flow j t - r.U j
    V p ((Y \ D) ∪ A) - V p Y ≤ 2 := by
  intro V
  let C := Y \ D
  have e : C ∪ D = Y := Finset.sdiff_union_of_subset sub
  have ca := Evo.support hc hy col on'
  have cd : r.sectorOK j p (C ∪ D) := by rwa [e]
  have count : (A.card:ℝ) + D.card ≤ r.a.C * (r.a.R j:ℝ)^2 := by
    have md : Run.move p id D = D := p.move_id fun x hx => (hy.2 x (sub hx)).1
    simp only [Run.coeff,md] at on'
    split at on'
    · simp only [mul_ne_zero_iff] at on'
      exact sz j p _ A D on'.1.1.1.1.2 on'.1.1.2
    contradiction
  obtain ⟨lp,small⟩ := fee_change v c n b
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) lp
  have u := period_increment nn first C A ca.1 (fun _ h => (ca.2 _ h).1)
  have w := period_increment nn first C D cd.1 (fun _ h => (cd.2 _ h).1)
  rw [e] at w
  refine (le_abs_self _).trans ((abs_sub_le _ (V p C) _).trans
    ((add_le_add u ((abs_sub_comm _ _).le.trans w)).trans ?_))
  rw [← add_mul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right count lp).trans small)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)

lemma incoming_le (n : Numeric r.a) (v : r.a.Valid) (c : r.a.Cold) (b : Budgets r j)
    (hc : Central r j p) (sz : ChangeSize r) (first : First r j p t)
    (hi : r.Inflow j) (hp : r.a.radius j ≤ p.L) (bound : coefficientBounds r j p)
    (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ p.domain) (hy : r.sectorOK j p Y)
    (len : l.length ≤ 7) (mem : ∀ o ∈ l, Allowed Y o) :
    r.incoming j p z t Y l (r.flow j t) ≤ ENNReal.ofReal (Real.exp 2 * r.a.δ j) := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi p hp z hz t ht Y hy l len mem) bot_le)
  unfold Run.incoming
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun D hd => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ?_
  rw [← integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  apply integrate_mono
  intro A col
  have sub := Finset.mem_powerset.mp hd
  by_cases e : r.coeff j p z t (Y \ D) D f.val A id = 0
  · simp only [partial_off bound hy sub f hz ht (len.trans (by decide)) mem e,abs_zero,
      zero_mul,ENNReal.ofReal_zero,mul_zero,le_refl]
  have d := change_le n v c b hc sz first hy sub f col e
  simp only [Pi.sub_apply] at d
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_left_comm,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [d])) (abs_nonneg _))

end Orient.Evo.Flow.Mass
