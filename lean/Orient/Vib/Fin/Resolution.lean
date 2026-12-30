import Orient.Vib.Fin.Bands

/-! Trace comparison in a common chart. The geometry is supplied as a
resolution into normalized block averages (including the constant mode).
The estimate uses only deterministic inequalities on its directions. -/
noncomputable section
open MeasureTheory Finset Orient.Vib.Cpl
namespace Orient.Vib.FinVol

variable {d e k : ℕ} (U : Law d k) (V : Law e k) (S : Box k)

structure Resolution (C r m : ℝ) where
  levels : ℕ
  band : ℕ → Band k
  size : ∀ j < levels, ((2:ℝ)^j)^4 ≤ r
  left : ∀ j < levels, (band j).Dual U (C*variance (2^j) (factor r m))
  right : ∀ j < levels, (band j).Dual V (C*variance (2^j) (factor r m))
  square : ∀ j < levels, ∀ z, energy U V (band j).dir z ≤
    C * cost (2^j) (factor r m) * S.total U V r m z

def traceCost (C : ℝ) := Real.sqrt (8*C^2*uniform (losses C))

variable {U V S} {C r m : ℝ} {J : Plan d e}

lemma one_band (bl : BrascampLieb) (h : CommonBox U V S C r m) (hj : Sync U V J)
    (R : Resolution U V S C r m) {j : ℕ} (hj' : j < R.levels) :
    |(R.band j).avg U - (R.band j).avg V| ≤
      (1/2:ℝ)^j * (traceCost C / factor r m ^ 5) := by
  let q := (2:ℝ)^j
  let y := factor r m
  have hy : 1 ≤ y := factor_ge _ _
  have py : 0 < y := zero_lt_one.trans_le hy
  have hc := h.pos
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have pq := zero_lt_one.trans_le hq
  have v : 0 < C * variance q y := by unfold variance; positivity
  have p : 0 < C * cost q y := by unfold cost; positivity
  have g : 0 < uniform (losses C) := by
    have := losses_pos hc
    unfold uniform; positivity
  have w : Budget J (S.total U V r m) (uniform (losses C)*decay r y) :=
    ⟨Box.total_int hj.1 S r m,h.bound bl hj⟩
  have u := ((w.mul p.le).major (Box.energy_int hj.1 _) (R.square j hj')).2
  apply le_of_sq_le_sq _ (by unfold traceCost; change 0 ≤ _ * (_ / y^5); positivity)
  rw [sq_abs]
  refine (Band.sq_diff bl hj.1 v (R.left j hj') (R.right j hj')).trans ?_
  refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
  have rate := band_rate hq (R.size j hj') hy
  calc
    _ = 4*C^2*uniform (losses C)*(variance q y*cost q y*decay r y) := by ring
    _ ≤ 4*C^2*uniform (losses C)*(2/(q*y^5)^2) := by gcongr
    _ = _ := by
      rw [mul_pow ((1/2:ℝ)^j),div_pow (traceCost C),traceCost,Real.sq_sqrt (by positivity),
        one_div (2:ℝ),inv_pow]
      change _ = (q⁻¹)^2 * (_ / (y^5)^2)
      field_simp
      ring

theorem resolved_trace (bl : BrascampLieb) (cn : CommonNoise)
    (h : CommonBox U V S C r m) (R : Resolution U V S C r m) :
    |(∑ j ∈ range R.levels, (R.band j).avg U) -
      (∑ j ∈ range R.levels, (R.band j).avg V)| ≤ 2*traceCost C / factor r m ^ 5 := by
  obtain ⟨J,hj⟩ := sync U V cn
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj' =>
    one_band bl h hj R (mem_range.mp hj')).trans ?_)
  rw [← sum_mul]
  have a : ∑ j ∈ range R.levels, (1/2:ℝ)^j ≤ 2 := by
    linarith [geom_sum_mul_neg (1/2:ℝ) R.levels,show 0 ≤ (1/2:ℝ)^R.levels by positivity]
  rw [mul_div_assoc]
  have p := zero_lt_one.trans_le (factor_ge r m)
  exact mul_le_mul_of_nonneg_right a (by unfold traceCost; positivity)

end Orient.Vib.FinVol
