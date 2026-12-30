import Order.StaticTaylor
import Order.OffsetWindow

noncomputable section
open LJ Real Finset
namespace Orient.Vib
open Concrete

def shallowRate (B η : ℝ) := (4*(200*B)/η+5)^2

def shellRate (B η C T K : ℝ) :=
  T*offsetConstant C*(5*B)^3*5000 +
    32*K*B^3*(4998+6*shallowRate B η) + siteCost B*shallowRate B η

theorem shell_rate {B η C T K l E δ : ℝ} (bp : 5 ≤ B) (ep : 0 < η) (cp : 0 < C)
    (tp : 1 ≤ T) (kp : 1 ≤ K) (lp : 0 < l) (hi : l ≤ 1)
    (nn : 0 ≤ E) (nd : 0 ≤ δ) (hd : δ ≤ 1) (k : ℕ) :
    T*δ*(1/16:ℝ)^k * (offsetConstant C*l^2*(5*B*2^k)^3*(5000*E)) +
      32*l*(K*δ*(1/16:ℝ)^k)*(B*2^k)^3*(4998*E+6*shallowRate B η*E) +
      (shallowRate B η*E*((2:ℝ)^k)^2)*(siteCost B*δ*(1/16:ℝ)^k) ≤
        shellRate B η C T K*(1/2:ℝ)^k*E := by
  have hb : 0 < B := by linarith
  have ht := zero_lt_one.trans_le tp
  have hk := zero_lt_one.trans_le kp
  have off : 0 < offsetConstant C := by unfold offsetConstant; positivity
  have shallow : 0 < shallowRate B η := by unfold shallowRate; positivity
  have site : 0 < siteCost B := by unfold siteCost; positivity
  have scale : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have rate : (1/16:ℝ)^k * ((2:ℝ)^k)^3 = (1/2:ℝ)^k := by
    rw [pow_right_comm (2:ℝ) k 3, ← mul_pow, show (1/16:ℝ)*2^3 = 1/2 by norm_num]
  calc
    _ ≤ T*1*(1/16:ℝ)^k * (offsetConstant C*1^2*(5*B*2^k)^3*(5000*E)) +
        32*1*(K*1*(1/16:ℝ)^k)*(B*2^k)^3*(4998*E+6*shallowRate B η*E) +
        (shallowRate B η*E*((2:ℝ)^k)^3)*(siteCost B*1*(1/16:ℝ)^k) := by
      gcongr
      norm_num
    _ = _ := by rw [← rate, shellRate]; ring

end Orient.Vib
