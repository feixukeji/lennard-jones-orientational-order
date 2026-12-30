import Order.GraphDrive

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned

def momentPrice (c B : ℝ) := MaxLinear.planeCost 1 * (768*(1+4*B)^2/c)

def rootPrice (A : ℝ) := 6*(16*(A+4)+5)^2

def seriesPrice (c A B : ℝ) :=
  96 * Mod.incidenceCost B * rootPrice A * momentPrice c B

lemma seriesPrice_pos {A c B : ℝ} (ha : 1 ≤ A) (hc : 0 < c) (hb : 5 ≤ B) :
    0 < seriesPrice c A B := by
  have := zero_lt_one.trans_le ha
  have : 0 < B := by linarith
  have := MaxLinear.planeCost_pos 1
  have := Mod.incidence_pos B
  unfold seriesPrice momentPrice rootPrice
  positivity

lemma dyadic_log {B : ℝ} (hb : 5 ≤ B) (k : ℕ) :
    listLog (B*2^k) ≤ (1+4*B)*((k:ℝ)+1) := by
  have bp : 0 < B := by linarith
  have up : 1+4*(B*2^k) ≤ (1+4*B)*2^k := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  have log := log_le_log (by positivity) up
  rw [log_mul (by positivity) (by positivity),log_pow] at log
  unfold listLog
  linarith only [log,log_le_sub_one_of_pos (by positivity : 0 < 1+4*B),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) k),mul_nonneg bp.le (Nat.cast_nonneg (α := ℝ) k)]

lemma moment_price {c B : ℝ} (hc : 0 < c) (hb : 5 ≤ B) (k : ℕ) :
    MaxLinear.planeCost 1 * (768*listLog (B*2^k)^2/c)^1 ≤
      momentPrice c B*((k:ℝ)+1)^2 := by
  have bp : 0 < B := by linarith
  have kn := zero_le_one.trans (listLog_ge (by positivity : 0 ≤ B*2^k))
  rw [pow_one]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kn (dyadic_log hb k) 2) (by norm_num)) hc.le)
    (MaxLinear.planeCost_pos 1).le).trans_eq ?_
  unfold momentPrice
  ring

lemma list_price {c A B : ℝ} (hc : 0 < c) (hb : 5 ≤ B) (k M : ℕ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (count : u ≤ Mod.incidenceCost B * 4^k) (roots : v ≤ rootPrice A * M^2) :
    96*((1/15:ℝ)^k)^2*u*(v*(momentPrice c B*((k:ℝ)+1)^2)) ≤
      seriesPrice c A B * M^2 * ((k:ℝ)+1)^2 * (1/50:ℝ)^k := by
  have mp : 0 ≤ momentPrice c B := by
    have := MaxLinear.planeCost_pos 1
    unfold momentPrice
    positivity
  have nn := hu.trans count
  have rp : 0 ≤ rootPrice A := by unfold rootPrice; positivity
  have ip := Mod.incidence_pos B
  have fee := mul_le_mul (mul_le_mul_of_nonneg_left count
    (by positivity : 0 ≤ 96*((1/15:ℝ)^k)^2)) (mul_le_mul_of_nonneg_right roots
      (by positivity : 0 ≤ momentPrice c B*((k:ℝ)+1)^2)) (by positivity) (by positivity)
  refine fee.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by norm_num : (1/15:ℝ)^2*4 ≤ 1/50) k)
    (by unfold seriesPrice; positivity)))
  rw [mul_pow ((1/15:ℝ)^2),pow_right_comm (1/15:ℝ) k 2]
  unfold seriesPrice
  ring

end Orient.Vib.Pinned
