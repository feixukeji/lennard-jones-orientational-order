import Orient.Vib.Gra.Agreement
import Orient.Rec.Depth

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Root

theorem last_scale (p : Period) (h : 8 ≤ p.L) :
    ∃ n : ℕ, 8*2^n ≤ p.L ∧ p.L ≤ 16*2^n := by
  let n := Nat.log 2 ⌊p.L/8⌋₊
  have nn : 0 ≤ p.L/8 := by linarith
  have pos : 0 < ⌊p.L/8⌋₊ := Nat.floor_pos.mpr (by linarith)
  have lo : (2:ℝ)^n ≤ p.L/8 := by
    exact_mod_cast (Nat.le_floor_iff nn).mp (Nat.pow_log_le_self 2 pos.ne')
  have hi : p.L/8 < (2:ℝ)^(n+1) := by
    exact_mod_cast (Nat.floor_lt nn).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊p.L/8⌋₊)
  rw [pow_succ] at hi
  exact ⟨n, by linarith only [lo], by linarith only [hi]⟩

theorem shallow_after {p : Period} {b : Record} {y : b.Space} {R : ℝ} {n k : ℕ}
    (hp : p.L ≤ 16*2^n) (hr : 32 ≤ R) (hk : n < k) (fix : b.K.Nonempty) :
    shallow p b y (R*2^k) = univ := by
  obtain ⟨z, hz⟩ := fix
  refine eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _, z, hz, ?_⟩
  refine (Rec.diameter p (y i) z).trans_lt ?_
  have step := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hk
  linarith only [hp, step, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (2:ℝ)^k)]

theorem exc_card {p : Period} {b : Record} {y : b.Space} {η R : ℝ}
    (he : 0 < η) (hr : 0 < R) (sep : separated p η (b.placed p y))
    (card : (b.placed p y).card = b.fixed+b.free) (k : ℕ) :
    ((shallow p b y (R*2^k)).card:ℝ) ≤ b.K.card*(4*R/η+5)^2*((2:ℝ)^k)^2 := by
  refine (shallow_count he (by positivity : 0 < R*2^k) sep card).trans ?_
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  simp only [div_eq_mul_inv]
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]

end Orient.Vib.Root
