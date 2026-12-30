import Order.WeightedSubtraction

/-! The two estimates for the collar slices use only a bound on the
sum of the local mass and gradient terms of the tested field. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete Cpl FinVol

variable {M a N : ℕ} {m B T : ℝ}

lemma detail_budget (hm : 16 ≤ M) (h : 2*a ≤ patchSize M)
    (f : Lattice → Fin N) (L : Read N) (j : ℕ) (hj : j < rootLevel M+1)
    (hb : 34*262144 ≤ B) (ht : 0 ≤ T)
    (bound : let D := enlarged (patchSize M) a
      Swap.Str.gradient D (field f L) + weight M m*Swap.Str.mass₂ D (field f L) ≤ 34*T) :
    let Y := B*M^2*T
    (∑ i, (L (sliceDir M a f j i))^2) ≤ (1/4:ℝ)^j*Y ∧
      (∑ i, (L (sliceDir M a f j i))^2) ≤ Y/(Cpl.factor M m)^4 := by
  intro Y
  let D := enlarged (patchSize M) a
  let n := patchSize M
  let k := FinVol.cost (2^j) (Cpl.factor M m)
  have nn : 0 ≤ k := by unfold k FinVol.cost; positivity
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (size_pos M)
  let u := max 1 (m*M)/M
  have high : 1 ≤ u*M := by
    rw [show u = max 1 (m*M)/M from rfl,div_mul_cancel₀ _ mp.ne']
    exact le_max_left ..
  have max_eq : max 1 (u*M) = max 1 (m*M) := by
    rw [max_eq_right high]
    exact div_mul_cancel₀ _ mp.ne'
  have factor_eq : Cpl.factor M u = Cpl.factor M m := congrArg Real.sqrt max_eq
  have weight_eq : weight M u = weight M m := by unfold Cpl.weight; rw [max_eq]
  have one (b) (mem : b ∈ corners a) :
      Swap.Str.mass₂ (square n) (part M (field (shifted f b) L) j) ≤
        65536*k*(34*T)*(M:ℝ)^2 := by
    have le := square_cost hm high (Nat.le_of_lt_succ hj) (field (shifted f b) L)
    dsimp only at le
    rw [factor_eq,weight_eq] at le
    have lower := shift_bound (n := n) f L mem
    have cap := (add_le_add lower.2
      (mul_le_mul_of_nonneg_left lower.1 (weight_pos mp m).le)).trans bound
    have nM : (n:ℝ) ≤ M := by
      exact_mod_cast (show n ≤ M by unfold n; have := (scale_bounds hm).1; omega)
    exact ((div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp
      (le.trans (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 65536*k)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le nM _) (by positivity))
  have lim : (∑ i, (L (sliceDir M a f j i))^2) ≤ k*Y := by
    refine (slice_sum h f L j).trans ((sum_le_sum one).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have size : ((corners a).card:ℝ)*65536*34 ≤ B := by
      linarith only [hb,show ((corners a).card:ℝ) ≤ 4 by exact_mod_cast corner_count a]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right size (by positivity :
      0 ≤ k*(M:ℝ)^2*T)).trans_eq (by unfold Y; ring))
    ring
  have py : 0 ≤ Y := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) ht
  constructor
  · refine lim.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) py)
    rw [pow_right_comm,← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact lim.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) py).trans_eq
    (by rw [one_div,div_eq_inv_mul]))

end Orient.Vib.Block
