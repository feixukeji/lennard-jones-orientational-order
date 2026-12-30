import SunHu.GridMoment

/-! One-step bound for increasing the degree of local count moments. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff MeasureTheory Filter Topology Real Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Moments
variable {p : Powers} {β μ : ℝ} {P : Measure Config}

theorem cell_cubic (p : Powers) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X, c*(N X)^3-C*N X ≤
      1/2 * ∑ x ∈ (tile 1).points X, ∑ y ∈ (tile 1).points X, p.potential ‖x-y‖ := by
  obtain ⟨c,C,cp,dp,h⟩ := Spec.cell_energy p
  refine ⟨c,C,cp,dp,?_⟩
  intro X
  let B := (tile 1).points X
  let x := fun i => (B.equivFin.symm i).val
  have i : Function.Injective x := Subtype.val_injective.comp B.equivFin.symm.injective
  have e : im x = B := by
    ext z
    simp only [im,mem_image,mem_univ,true_and]
    refine ⟨?_,fun hz => ⟨B.equivFin ⟨_,hz⟩,by simp [x]⟩⟩
    rintro ⟨j,rfl⟩
    exact (B.equivFin.symm j).2
  have a := h B.card 0 1 one_pos le_rfl x i fun j =>
    ((Window.mem_points _ _ _).mp (B.equivFin.symm j).2).2
  rw [← EF_im p.n_gt p.hm i,e] at a
  apply le_trans _ a
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ cp.le
  unfold N
  change (B.card:ℝ)^3 ≤ (B.card:ℝ)^(1+p.m/2)
  have w : (3:ℝ) ≤ 1+p.m/2 := by linarith [p.hm,p.hn]
  rcases Nat.eq_zero_or_pos B.card with j|j
  · rw [j,Nat.cast_zero,Real.zero_rpow (by linarith : 1+p.m/2 ≠ 0)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast j : (1:ℝ) ≤ B.card) w

theorem outside_bound (p : Powers) : ∃ C : ℝ, 0 < C ∧
    ∀ X : Config, Decays p X → total p X < ⊤ →
    ∀ z ∈ (tile 1).points X, -(C*(total p X).toReal) ≤ field p (X.out (tile 1).carrier) z := by
  obtain ⟨D,b,g⟩ := GB.V_ge p.n_gt p.hm
  let C := D*(3:ℝ)^p.n
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro X h t z hz
  let Y := X.out (tile 1).carrier
  have x := Decays.out X (tile 1) h
  have e : ‖z‖ ≤ 2 := norm_le_of_square (L:=1)
    ((Window.mem_points _ _ _).mp hz).2 |>.trans (by norm_num)
  have v : (∑' y : Y.1, dcy p.n y.val) ≤ (total p X).toReal := by
    have u : (∑' y : Y.1, dcy p.n y.val) ≤ ∑' y : X.1, dcy p.n y.val :=
      Summable.tsum_le_tsum_of_inj
        (Set.inclusion (show Y.1 ⊆ X.1 from fun _ u => u.1)) (Set.inclusion_injective _)
        (fun _ _ => (dcy_pos _ _).le) (fun _ => le_rfl) x h
    have r := ENNReal.toReal_mono t.ne (grid_le p X)
    rw [X.lintegral_meas,ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at r
    simp only [ENNReal.toReal_ofReal (dcy_pos _ _).le] at r
    exact u.trans r
  apply (neg_le_neg (mul_le_mul_of_nonneg_left v cp.le)).trans
  have j (y : Y.1) : -(C*dcy p.n y.val) ≤ p.potential ‖z-y.val‖ := by
    apply le_trans _ (g _)
    rw [neg_le_neg_iff]
    unfold C
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ b.le
    have k := norm_le_norm_sub_add y.val z
    rw [norm_sub_rev] at k
    have w := rpow_le_rpow_of_nonpos (by positivity : 0 < 1+‖y.val‖)
      (by linarith [norm_nonneg (z-y.val)] : 1+‖y.val‖ ≤ 3*(1+‖z-y.val‖))
      (neg_nonpos.mpr p.n_pos.le)
    rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
      inv_mul_le_iff₀ (by positivity)] at w
    exact w
  rw [←tsum_mul_left,←tsum_neg]
  exact Summable.tsum_le_tsum j (Summable.mul_left C x).neg (Decays.vsum Y x z)




theorem step_bound (g : GibbsState p.m p.n β μ P) (s : Stationary P) (hb : 0 < β) :
    ∃ c D B : ℝ, 0 < c ∧ ∀ᵐ X ∂P, N X ^ 2 ≤
      (max (cost p β μ X) 0 / β + B + D*(total p X).toReal)/c := by
  let := g.prob
  obtain ⟨c,C,hc,hC,u⟩ := cell_cubic p
  obtain ⟨D,hD,k⟩ := outside_bound p
  have i := (count_L2 (p:=p) g s hb).integrable (by norm_num)
  refine ⟨c,D,C+|μ|,hc,?_⟩
  filter_upwards [root_decay g s hb,finite s i p] with X decay t
  have e : N X*(-(D*(total p X).toReal)) ≤
      ∑ z ∈ (tile 1).points X, field p (X.out (tile 1).carrier) z := by
    simpa only [sum_const,nsmul_eq_mul,N] using (sum_le_sum (k X decay t))
  let A := max (cost p β μ X) 0 / β
  have a : 0 ≤ A := div_nonneg (le_max_right _ _) hb.le
  have l : Cutoff.energy p (tile 1) X - μ*N X ≤ A := by
    rw [show A = max (cost p β μ X) 0 / β from rfl,le_div_iff₀ hb,mul_comm]
    exact le_max_left _ _
  unfold Cutoff.energy at l
  rw [le_div_iff₀ hc]
  change N X^2*c ≤ A+_+_
  rcases Nat.eq_zero_or_pos ((tile 1).points X).card with z|z
  · rw [show N X = 0 by unfold N; rw [z];simp]
    linarith [abs_nonneg μ,mul_nonneg hD.le (ENNReal.toReal_nonneg (a:=total p X))]
  · have y : 1 ≤ N X := by unfold N; exact_mod_cast z
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le y)
    linarith [u X,mul_le_mul_of_nonneg_left y a,
      mul_le_mul_of_nonneg_left (le_abs_self μ) (count_nonneg X)]

theorem cost_power (g : GibbsState p.m p.n β μ P) {k : ℕ} (hk : 0 < k) :
    MemLp (fun X => max (cost p β μ X) 0) k P := by
  let := g.prob
  let F := fun X => max (cost p β μ X) 0
  have m : Measurable F := (cost_meas _ _ _).max measurable_const
  have kp : (k:ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have e : (k:ℝ≥0∞) ≠ ⊤ := by finiteness
  apply (memLp_norm_rpow_iff m.aestronglyMeasurable kp e).mp
  rw [ENNReal.div_self kp e,memLp_one_iff_integrable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  apply ((cost_exp (p:=p) g).mul_const (k.factorial:ℝ)).mono'
    (m.norm.pow_const _).aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ F X from le_max_right _ _)]
  unfold F
  rcases le_total 0 (cost p β μ X) with h|h
  · rw [max_eq_left h]
    exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ h k)
  · rw [max_eq_right h,zero_pow hk.ne']
    positivity




theorem unit_moments (g : GibbsState p.m p.n β μ P) (s : Stationary P) (hb : 0 < β)
    (k : ℕ) : MemLp N k P := by
  let := g.prob
  have two := count_L2 (p:=p) g s hb
  induction k with
  | zero => exact two.mono_exponent (by norm_num)
  | succ k ih =>
    by_cases e : k = 0
    · subst k
      exact two.mono_exponent (by norm_num)
    have hk := Nat.pos_of_ne_zero e
    have q : 1 ≤ (k:ℝ≥0∞) := by exact_mod_cast hk
    obtain ⟨c,D,B,_,h⟩ := step_bound g s hb
    simp_rw [div_eq_mul_inv] at h
    have a := ((((cost_power g hk).mul_const β⁻¹).add (memLp_const B)).add
      ((total_lp s q ih p).const_mul D)).mul_const c⁻¹
    have b : MemLp (fun X => (N X)^2) (k:ℝ≥0∞) P := a.mono'
      (meas_N.pow_const _).aestronglyMeasurable (by
        filter_upwards [h] with X hx
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hx)
    have t : MemLp N ((k:ℝ≥0∞)*2) P := by
      apply (memLp_norm_rpow_iff (q:=2) meas_N.aestronglyMeasurable
        (by norm_num) (by finiteness)).mp
      simpa only [ENNReal.mul_div_cancel_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness),
        ENNReal.toReal_ofNat,Real.norm_eq_abs,abs_of_nonneg (count_nonneg _),
        Real.rpow_two] using b
    exact t.mono_exponent (by exact_mod_cast (show k+1 ≤ k*2 by omega))

end SunHu.Moments

