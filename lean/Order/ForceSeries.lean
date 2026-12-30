import Order.ForceData

noncomputable section
open LJ Real MeasureTheory Finset
namespace Orient.Vib.Mod
open Concrete Cpl

private lemma radius_cost {r : ℝ} (hr : 0 < r) {k : ℕ} (h : r ≤ 2^k) :
    r^5 * √r ≤ (46:ℝ)^k := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = r^11 := by rw [mul_pow, sq_sqrt hr.le]; ring
    _ ≤ ((2:ℝ)^k)^11 := pow_le_pow_left₀ hr.le h _
    _ ≤ ((46:ℝ)^k)^2 := by
      rw [pow_right_comm (2:ℝ) k 11, pow_right_comm (46:ℝ) k 2]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem series_budget :
    ∃ C > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {K r : ℝ},
      0 ≤ K → 0 < r → ∀ (I : Finset ℕ), (∀ k ∈ I, r ≤ (2:ℝ)^k) →
      ∀ G : ℕ → Ω → ℝ,
        (∀ k ∈ I, Budget P (G k) (K*((k:ℝ)+1)^2*(1/50:ℝ)^k)) →
        ∃ g, Budget P g (C*K/(r^5*√r)) ∧ ∀ z : Ω, ∀ f : ℕ → ℝ,
          (∀ k ∈ I, (f k)^2 ≤ G k z) → (∑ k ∈ I, f k)^2 ≤ g z := by
  let w (k : ℕ) := (49/50:ℝ)^k
  have wp (k) : 0 < w k := by unfold w; positivity
  let term (k : ℕ) := ((k:ℝ)+1)^2 * (46/49:ℝ)^k
  have nn (k) : 0 ≤ term k := by unfold term; positivity
  have summable : Summable term := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(46/49:ℝ)‖ < 1)
    convert (h.comp_injective (i := fun k : ℕ => k+1)
      (fun _ _ e => Nat.add_right_cancel e)).mul_left (49/46:ℝ) using 1
    ext k
    simp only [term, Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have pos := summable.tsum_pos nn 0 (by norm_num [term])
  refine ⟨50 * ∑' k, term k, mul_pos (by norm_num) pos, ?_⟩
  intro Ω _ P K r hk hr I size G pay
  let price (k : ℕ) := (w k)⁻¹ * (K*((k:ℝ)+1)^2*(1/50:ℝ)^k)
  have total := Budget.sum (s := I) (F := fun k z => (w k)⁻¹ * G k z) (A := price)
    (fun k h => (pay k h).mul (inv_pos.mpr (wp k)).le)
  refine ⟨_, (total.mul (by norm_num : (0:ℝ) ≤ 50)).mono ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), mul_assoc, mul_assoc (50:ℝ) _ K, sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (summable.sum_le_tsum I (fun k _ => nn k)) hk)
    rw [sum_mul]
    refine sum_le_sum fun k h => ?_
    have hp : 0 ≤ price k := by unfold price w; positivity
    refine (mul_le_mul_of_nonneg_left (radius_cost hr (size k h)) hp).trans_eq ?_
    unfold price w term
    rw [show (46/49:ℝ) = (49/50:ℝ)⁻¹ * (1/50) * 46 by norm_num, mul_pow, mul_pow, inv_pow]
    ring
  intro z f bound
  have weights : ∑ k ∈ I, w k ≤ 50 := by
    have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 49/50) (by norm_num)
    refine (h.sum_le_tsum I (fun k _ => (wp k).le)).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have nonneg (k) (h : k ∈ I) : 0 ≤ (w k)⁻¹ * G k z :=
    mul_nonneg (inv_pos.mpr (wp k)).le ((sq_nonneg _).trans (bound k h))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right weights (sum_nonneg nonneg))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun k _ => (wp k).le) nonneg ?_
  intro k h
  rw [mul_inv_cancel_left₀ (wp k).ne']
  exact bound k h

end Orient.Vib.Mod
