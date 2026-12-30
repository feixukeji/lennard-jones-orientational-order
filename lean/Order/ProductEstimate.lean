import Order.PhiLine

noncomputable section
open Real
namespace Orient.Vib.Mod

lemma product_estimate {K C δ t D f d e g u v : ℝ}
    (hk : 1 ≤ K) (hc : 1 ≤ C) (hd : 0 ≤ δ) (ht : 0 ≤ t) (hD : 0 ≤ D)
    {s : ℝ} (le : s ≤ t)
    (hf : |f| ≤ 1) (h₁ : |d| * s ≤ K*t*D) (h₂ : |e| * s ≤ K*t*D^2)
    (hg : |g| ≤ C*δ*s) (hu : |u| ≤ C*δ*s*D) (hv : |v| ≤ C*δ*s*D^2) :
    |e*g+2*d*u+f*v| ≤ 4*K*C*δ*t*D^2 := by
  have hkp := zero_le_one.trans hk
  have hcp := zero_le_one.trans hc
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have x := mul_le_mul_of_nonneg_left hg (abs_nonneg e)
  have y := mul_le_mul_of_nonneg_left hu (abs_nonneg d)
  have z := mul_le_mul hf hv (abs_nonneg _) zero_le_one
  have w := mul_le_mul_of_nonneg_left (le.trans (le_mul_of_one_le_left ht hk))
    (show 0 ≤ C*δ*D^2 by positivity)
  linarith only [x,y,z,w,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C*δ*D by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C*δ by positivity)]

end Orient.Vib.Mod
