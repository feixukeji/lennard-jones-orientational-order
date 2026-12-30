import Orient.Vib.Mod.Periodic

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

theorem log_absorb (m : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ,
      let V := offsets (B*2^k)
      let N := ((V.card:ℝ)+1)^2
      (1+log N)^m * (1/16:ℝ)^k ≤ C*(4/63:ℝ)^k := by
  let D := (4 * B + 3)^2 + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (sq_nonneg _)
  let A := 5 + 2 * log D
  have hA : 0 ≤ A := add_nonneg (by norm_num) (mul_nonneg (by norm_num) (log_nonneg hD))
  let S := ∑' n : ℕ, (n : ℝ)^m * (63/64 : ℝ)^n
  have moment (k : ℕ) : ((k : ℝ) + 1)^m * (63/64 : ℝ)^k ≤ 64/63 * S := by
    have summable := summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(63/64 : ℝ)‖ < 1)
    have term : ((k + 1 : ℕ) : ℝ)^m * (63/64 : ℝ)^(k + 1) ≤ S :=
      summable.le_tsum (k + 1) (fun _ _ => by positivity)
    rw [Nat.cast_add, Nat.cast_one, pow_succ] at term
    linarith only [term]
  refine ⟨max 1 (A^m * (64/63 * S)), le_max_left _ _, ?_⟩
  intro k V N
  have ht : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have count : (V.card : ℝ) + 1 ≤ D * ((2 : ℝ)^k)^2 := by
    unfold D
    rw [add_mul, one_mul]
    exact add_le_add (offsets_count hb ht) (one_le_pow₀ ht)
  have growth : 1 + log N ≤ A * ((k : ℝ) + 1) := by
    have lg := log_le_log (by positivity) count
    rw [log_mul (zero_lt_one.trans_le hD).ne' (by positivity), log_pow, log_pow] at lg
    have two : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have kn := Nat.cast_nonneg (α := ℝ) k
    unfold N A
    rw [log_pow]
    push_cast at lg ⊢
    linarith only [lg, kn, mul_le_mul_of_nonneg_left two kn, mul_nonneg (log_nonneg hD) kn]
  have hN : 1 ≤ N := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have nn := add_nonneg zero_le_one (log_nonneg hN)
  rw [show (1/16 : ℝ) = 63/64 * (4/63) by norm_num, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn growth m) (by positivity)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (moment k) (pow_nonneg hA m)

end Orient.Vib.Mod
