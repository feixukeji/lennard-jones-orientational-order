import Order.RayCharge
import Order.OpenPatch

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned

def meanCost (c : ℝ) := 4*rayCost*(1+41^2*800/c)

lemma meanCost_pos {c : ℝ} (hc : 0 < c) : 0 < meanCost c := by
  have := rayCost_pos
  unfold meanCost
  positivity

lemma mass_length {M : ℕ} {t : ℝ} (hm : 0 < M) (ht : startMass M ≤ t)
    (small : √(2*t) ≤ 1) :
    ∃ H : ℕ, 0 < H ∧ H ≤ M ∧ 1/2 ≤ H*√(2*t) ∧ H*√(2*t) ≤ 1 := by
  let m := √(2*t)
  have mp : 0 < m := sqrt_pos.mpr (mul_pos (by norm_num)
    (lt_of_lt_of_le (by unfold startMass; positivity) ht))
  let H := ⌊1/m⌋₊
  have one : 1 ≤ H := Nat.le_floor (by rw [Nat.cast_one,one_le_div mp]; exact small)
  have low : (H:ℝ)*m ≤ 1 := (le_div_iff₀ mp).mp (Nat.floor_le (by positivity))
  have hi : 1 < ((H:ℝ)+1)*m := (div_lt_iff₀ mp).mp (Nat.lt_floor_add_one _)
  have ge : 1 ≤ (M:ℝ)*m := by rw [mul_comm]; exact (Mod.large_mass hm ht).1
  exact ⟨H,one,Nat.cast_le.mp (le_of_mul_le_mul_right (low.trans ge) mp),
    by linarith only [hi,le_mul_of_one_le_left mp.le (show (1:ℝ) ≤ H by exact_mod_cast one)],low⟩

lemma ray_normalize {c r t m h X Y Z : ℝ}
    (hc : 0 < c) (hr : 0 < r) (ht : 0 < t) (hm : m = √(2*t))
    (hh : 0 < h) (lo : 1/2 ≤ h*m) (hi : h*m ≤ 1)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (bound : h*(r^2*X) ≤ 2*rayCost*r * (Y+h^2*(41^2*800*Z))) :
    X ≤ meanCost c/(m*r) * (c*Z+2*t*Y) := by
  have mp : 0 < m := hm.symm ▸ (by positivity : 0 < √(2*t))
  have eq : m^2 = 2*t := by rw [hm,sq_sqrt (by positivity)]
  have h2 := pow_le_pow_left₀ (mul_pos hh mp).le hi 2
  rw [mul_pow,one_pow] at h2
  have z : m^2 * (Y + h^2*(41^2*800*Z)) ≤ (1+41^2*800/c)*(c*Z+2*t*Y) := by
    rw [mul_add,← mul_assoc _ (h^2),mul_comm (m^2) (h^2),eq]
    rw [eq] at h2
    calc
      _ ≤ 2*t*Y + 41^2*800*Z := add_le_add le_rfl (mul_le_of_le_one_left (by positivity) h2)
      _ = 2*t*Y + (41^2*800/c)*(c*Z) := by field_simp
      _ ≤ _ := by
        rw [add_mul 1,one_mul]
        exact add_le_add (le_add_of_nonneg_left (by positivity))
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  have k := rayCost_pos
  have e := mul_le_mul_of_nonneg_left bound (sq_nonneg m)
  have lead := mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ m*r^2*X)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hr
  unfold meanCost
  linarith only [e,lead,mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*rayCost*r)]

end Orient.Vib.Pinned
