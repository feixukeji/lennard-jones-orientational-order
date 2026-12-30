import SunHu.LocalEnergy

/-! Comparison with the signed conditional energy. Only a bounded
attractive tail is charged separately, even across the square boundary. -/
open LJ LJ.Local LJ.Low LJ.LowStatement MeasureTheory Real Filter Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Cutoff

theorem weight_bound (p : Powers) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ z : Plane,
      weight p z ≤ C*p.potential ‖z‖ + D*dcy p.n z := by
  obtain ⟨η,hη,t,e⟩ := p.repulsion
  obtain ⟨A,a,b⟩ := GB.V_ge p.n_gt p.hm
  have np := p.n_pos
  have mp := p.m_pos
  have gp := p.gap
  obtain ⟨T,hT,l⟩ := pow_le_dcy hη np.le p.hm.le
  obtain ⟨R,hR,u⟩ := pow_le_dcy hη np.le le_rfl
  let C := 4*(p.m-p.n)/p.n
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < T+R+C*A := by positivity
  refine ⟨C,T+R+C*A,cp,dp,?_⟩
  intro z
  have q := dcy_pos p.n z
  rcases le_or_gt η ‖z‖ with y|y
  · unfold weight Powers.potential
    linarith [l z y,u z y,mul_le_mul_of_nonneg_left (b z) cp.le]
  apply le_trans _ (le_add_of_nonneg_right (mul_pos dp q).le)
  by_cases h : ‖z‖ = 0
  · simp [h,weight,Powers.potential,Gen.V,zero_rpow (neg_ne_zero.mpr mp.ne'),
      zero_rpow (neg_ne_zero.mpr np.ne')]
  have r := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h)
  apply le_trans _ (mul_le_mul_of_nonneg_left (e _ r y) cp.le)
  rw [←mul_assoc,show C*(p.n/(2*(p.m-p.n))) = 2 by unfold C; field_simp; norm_num]
  unfold weight
  linarith [rpow_le_rpow_of_exponent_ge r (y.le.trans t) (neg_le_neg p.hm.le)]

variable {X : Config} {p : Powers}

theorem Decays.dsum (h : Decays p X) (x : Plane) :
    Summable fun y : X.1 => dcy p.n (x-y.val) := by
  apply Summable.of_nonneg_of_le (fun _ => (dcy_pos _ _).le) _
    (Summable.mul_left ((1+‖x‖)^p.n) h)
  intro y
  have e : 1+‖y.val‖ ≤ (1+‖x‖)*(1+‖x-y.val‖) := by
    have k := norm_le_norm_sub_add y.val x
    rw [norm_sub_rev] at k
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg (x-y.val))]
  have r := rpow_le_rpow_of_nonpos (by positivity) e (neg_nonpos.mpr p.n_pos.le)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖), inv_mul_le_iff₀ (by positivity)] at r
  exact r

theorem Decays.wsum (h : Decays p X) (x : Plane) :
    Summable fun y : X.1 => weight p (x-y.val) :=
  (Decays.power X h x p.hm.le).add (Decays.power X h x le_rfl)

def loads (W : Window) (k : Plane → ℝ) (X : Config) :=
  ∑ x ∈ W.points X, ∑' y : X.1, k (x-y.val)

theorem loads_meas (W : Window) {k : Plane → ℝ} (m : Measurable k) :
    Measurable (loads W k) :=
  rsum W measurable_id (f:=fun X x => ∑' y : X.1, k (x-y.val))
    (meas_series measurable_fst (f:=fun u : Config × Plane => fun y => k (u.2-y))
      (m.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)))

theorem loads_sum (W : Window) {k : Plane → ℝ}
    (h : ∀ x, Summable fun y : X.1 => k (x-y.val)) :
    loads W k X = (∑ x ∈ W.points X, ∑ y ∈ W.points X, k (x-y)) +
      ∑ x ∈ W.points X, ∑' y : (X.out W.carrier).1, k (x-y.val) := by
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun x _ => sum_inside X W (f:=fun y => k (x-y)) (h x))

theorem loads_bound {C D : ℝ} (W : Window) (h : Decays p X)
    (d : 0 < D)
    (b : ∀ z, weight p z ≤ C*p.potential ‖z‖+D*dcy p.n z) :
    loads W (weight p) X ≤ 2*C*energy p W X + 2*D*loads W (dcy p.n) X := by
  let A := W.points X
  let Y := X.out W.carrier
  have o := Decays.out X W h
  have i (x : Plane) : (∑ y ∈ A, weight p (x-y)) ≤
      C*(∑ y ∈ A, p.potential ‖x-y‖) + D*(∑ y ∈ A, dcy p.n (x-y)) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun _ _ => b _)
  have j (x : Plane) : (∑' y : Y.1, weight p (x-y.val)) ≤ C*field p Y x +
      D*(∑' y : Y.1, dcy p.n (x-y.val)) := by
    have w := Decays.wsum o x
    have v := (Decays.vsum Y o x).mul_left C
    have t := (Decays.dsum o x).mul_left D
    have k := w.tsum_le_tsum (fun _ => b _) (v.add t)
    rw [v.tsum_add t,tsum_mul_left,tsum_mul_left] at k
    exact k
  have a := sum_le_sum (s:=A) (fun x _ => i x)
  have z := sum_le_sum (s:=A) (fun x _ => j x)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at a z
  have nn : 0 ≤ ∑ x ∈ A, ∑' y : Y.1, weight p (x-y.val) :=
    sum_nonneg fun _ _ => tsum_nonneg fun _ => by unfold weight; positivity
  have u : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, dcy p.n (x-y) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => (dcy_pos _ _).le
  rw [loads_sum W (Decays.wsum h),loads_sum W (Decays.dsum h),energy]
  dsimp only [A,Y] at a z nn u
  linarith [mul_nonneg d.le u]

end SunHu.Cutoff

