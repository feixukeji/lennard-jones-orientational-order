import Order.AcrossHoles

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

lemma buffer_range (w : Window) :
    ∀ᶠ a in table w, ∀ l ∈ FinVol.interval a.w,
      baseLength w ≤ l ∧ 2/a.η^2 ≤ a.buffer*l := by
  have p := base_pos w
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun η _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 1 < 26) (2/η^2/baseLength w)] with f bound
  refine .of_forall fun _ _ _ l mem => ?_
  have low : baseLength w ≤ l/2 := base_le mem
  have hl : baseLength w ≤ l := by linarith
  refine ⟨hl,?_⟩
  change 2/η^2 ≤ ⌈f 1⌉₊*l
  exact ((div_le_iff₀ p).mp (bound.le.trans (Nat.le_ceil _))).trans
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

def holeCost (A d : ℝ) := 4*A*countFactor d*valueFactor d

lemma shell_cost {A d T E : ℝ} (ha : 0 < A) (_hd : 0 < d) (ht : 0 < T) :
    A/T^8*(4*(countFactor d*T^3)*(valueFactor d*T^3*E)) =
      holeCost A d / T^2 * E := by
  unfold holeCost
  field_simp

lemma cost_tail {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ T ≥ R, ∀ n : ℕ, ∀ E ≥ (0:ℝ), ∀ f : ℕ → ℝ,
      (∀ k < n, |f k| ≤ C/(T*2^k)^2*E) → |∑ k ∈ range n, f k| ≤ ε*E := by
  refine ⟨max 1 (√(2*C/ε)),le_max_left ..,fun T large n E hn f cost => ?_⟩
  have ht : 1 ≤ T := (le_max_left ..).trans large
  have pt := zero_lt_one.trans_le ht
  have b := pow_le_pow_left₀ (sqrt_nonneg _) ((le_max_right ..).trans large) 2
  rw [Real.sq_sqrt (by positivity),div_le_iff₀ he] at b
  have co : C/T^2 ≤ ε/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [b])
  have g : ∑ k ∈ range n, (1/4:ℝ)^k ≤ 2 := by
    linarith only [geom_sum_mul (1/4:ℝ) n,show 0 ≤ (1/4:ℝ)^n by positivity]
  calc
    _ ≤ ∑ k ∈ range n, C/(T*2^k)^2*E :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => cost k (mem_range.mp hk))
    _ = C/T^2*E * ∑ k ∈ range n, (1/4:ℝ)^k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_pow,pow_right_comm (2:ℝ),show (2:ℝ)^2 = 4 by norm_num,one_div,inv_pow]
      ring
    _ ≤ ε/2*E * 2 := mul_le_mul (mul_le_mul_of_nonneg_right co hn) g
      (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = ε*E := by ring

def extras {b : Record} (a : Params) (p : Period) (y : b.Space) (n : ℕ) (S : ℕ → Shell b)
    (u : b.Space) := ∑ k ∈ range n, (S k).energy a p y u

end Orient.Vib.Pinned
