import Orient.Vib.Fin.Wall

/-! Pointwise removal of the quadratic continuation, including exactly
on the singular boundary. -/
noncomputable section
open Filter Set Topology Real
open scoped ENNReal
namespace Orient.Vib.FinVol

def boltz (q : ℝ≥0∞) := if q = ⊤ then 0 else exp (-q.toReal)

lemma boltz_add (p q : ℝ≥0∞) : boltz (p+q) = boltz p * boltz q := by
  by_cases a : p = ⊤
  · simp [boltz,a]
  by_cases b : q = ⊤
  · simp [boltz,b]
  rw [boltz,boltz,boltz,ite_eq_right (ENNReal.add_ne_top.mpr ⟨a,b⟩),ite_eq_right a,
    ite_eq_right b,ENNReal.toReal_add a b,neg_add,Real.exp_add]

lemma boltz_sum {ι : Type} (s : Finset ι) (f : ι → ℝ≥0∞) :
    boltz (∑ i ∈ s, f i) = ∏ i ∈ s, boltz (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boltz]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,boltz_add,ih]

namespace Radial

def join (n : ℕ) := 1 - 1/((n:ℝ)+9)

lemma join_mem (n : ℕ) : join n ∈ Ioo (3/4:ℝ) 1 := by
  unfold join
  constructor
  · have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 9)
      (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n))
    linarith
  exact sub_lt_self _ (by positivity)

lemma join_limit : Tendsto join atTop (𝓝 1) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have t : Tendsto (fun n : ℕ => (n:ℝ)+9) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) h
  have g := (tendsto_const_nhds (x := (1:ℝ))).div_atTop t
  simpa only [sub_zero] using! g.const_sub 1

lemma diverge : Tendsto (fun n => raw (join n)) atTop atTop := by
  have e : Tendsto (fun n : ℕ => exp (-12)*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (exp_pos _)
  apply tendsto_atTop_mono _ e
  intro n
  have a := (join_mem n).1
  have p : 0 < join n - 1/2 := by linarith
  have b : exp (-12) ≤ exp (-3/(join n-1/2)) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ p).mpr (by linarith))
  rw [formula (by linarith),show 1-join n = 1/((n:ℝ)+9) by unfold join; ring,
    one_div ((n:ℝ)+9),inv_pow,div_inv_eq_mul]
  exact mul_le_mul b ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 9)).trans
    (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide : 8 ≠ 0)))
    (Nat.cast_nonneg _) (exp_pos _).le

lemma pointwise (x : ℝ) :
    Tendsto (fun n => exp (-cut (join n) x)) atTop (𝓝 (boltz (wall x))) := by
  rcases lt_or_ge x 1 with hx|hx
  · have b : boltz (wall x) = exp (-raw x) := by
      rcases le_or_gt x (1/2) with h|h
      · rw [wall,ite_eq_left h,flat h]; simp [boltz]
      rw [wall,ite_eq_right h.not_ge,ite_eq_left hx,boltz,ite_eq_right ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity),formula h]
    rw [b]
    apply tendsto_const_nhds.congr'
    filter_upwards [join_limit.eventually (lt_mem_nhds hx)] with n hn
    rw [cut,ite_eq_left hn.le]
  have z : boltz (wall x) = 0 := by
    rw [wall,ite_eq_right (by linarith : ¬ x ≤ 1/2),ite_eq_right (not_lt.mpr hx)]
    simp [boltz]
  rw [z]
  apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
  refine tendsto_atTop_mono ?_ diverge
  intro n
  have h := (join_mem n).2
  exact le_trans (by rw [cut,ite_eq_left le_rfl]) (monotone h (h.le.trans hx))

lemma list_limit (l : List ℝ) :
    Tendsto (fun n => exp (-(l.map (cut (join n))).sum)) atTop
      (𝓝 (boltz (l.map wall).sum)) := by
  induction l with
  | nil => simp [boltz]
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,neg_add,Real.exp_add,boltz_add]
    exact (pointwise x).mul ih

end Radial
end Orient.Vib.FinVol
