import SunHu.Reduction

/-! §9.2. Superlinear cell energy before adding periodic image terms.
For m>n≥6 the precise power is 1+m/2. -/
open LJ LJ.Low LJ.Local Finset Real Filter
noncomputable section
namespace SunHu.Spec

theorem cell_pairs {k : ℕ} (h : 16 ≤ (k:ℝ)) {z : Plane} {L : ℝ}
    (hl : 0 < L) (le : L ≤ 1) {x : Fin k → Plane}
    (inside : ∀ i, x i ∈ Local.square z L) :
    ∃ q : ℕ, ∃ f : Fin k → (Fin 2 → Fin q),
      (∀ i j, f j = f i → ‖x i-x j‖ ≤ 8/√(k:ℝ)) ∧
      2*(k:ℝ) ≤ ∑ i, ∑ j, if f j = f i then (1:ℝ) else 0 := by
  let q := ⌊√(k:ℝ)/2⌋₊
  have kp : 0 < (k:ℝ) := by linarith
  have a : 4 ≤ √(k:ℝ) := by
    nlinarith [sq_sqrt kp.le,sqrt_nonneg (k:ℝ)]
  have t : √(k:ℝ)/4 ≤ (q:ℝ) := by
    unfold q
    linarith [Nat.lt_floor_add_one (√(k:ℝ)/2)]
  have qp : 0 < (q:ℝ) := by linarith
  have qt : (q:ℝ)^2 ≤ k/4 := by
    have b : (q:ℝ) ≤ √(k:ℝ)/2 := Nat.floor_le (by positivity)
    nlinarith [sq_sqrt kp.le]
  obtain ⟨f,b⟩ := bins hl qp inside
  refine ⟨q,f,fun i j e => (b i j e).trans ?_,?_⟩
  · rw [div_le_div_iff₀ qp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right le (sqrt_nonneg (k:ℝ))]
  · have t := pairs f
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at t
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos qp)
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right qt kp.le]) t

theorem global_lower (p : Powers) : ∃ D : ℝ, 0 < D ∧ ∀ z : Plane, -D ≤ p.potential ‖z‖ := by
  obtain ⟨D,b,g⟩ := GB.V_ge p.n_gt p.hm
  exact ⟨D,b,fun z => (neg_le_neg (mul_le_of_le_one_right b.le
    (dcy_le_one p.n_pos.le z))).trans (g z)⟩

theorem high_energy (p : Powers) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ (z : Plane) (L : ℝ), 0 < L → L ≤ 1 →
    ∀ x : Fin k → Plane, Function.Injective x → (∀ i, x i ∈ Local.square z L) →
      c*(k:ℝ)^(1+p.m/2) ≤ Gen.energy p.m p.n x := by
  obtain ⟨D,hD,low⟩ := global_lower p
  obtain ⟨η,he,_,rep⟩ := p.repulsion
  let A := p.n/(2*(p.m-p.n))
  let c := A*(8:ℝ)^(-p.m)
  have a : 0 < A := div_pos p.n_pos (mul_pos zero_lt_two p.gap)
  have pos : 0 < c := by unfold c; positivity
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*D/c)),
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (8/η))]
    with k h b u z L hl le x inj inside
  have kp : 0 < (k:ℝ) := by linarith
  have sp := sqrt_pos_of_pos kp
  have sm : 8/√(k:ℝ) < η := by
    rw [div_lt_iff₀ sp]
    change 8/η < √(k:ℝ) at u
    linarith [(div_lt_iff₀ he).mp u]
  obtain ⟨q,f,d,g⟩ := cell_pairs h hl le inside
  let R := c*(k:ℝ)^(p.m/2)
  have rp : 0 < R := by unfold R; positivity
  have close (r : ℝ) (hr : 0 < r) (le : r ≤ 8/√(k:ℝ)) : R ≤ p.potential r := by
    apply le_trans _ (rep _ hr (le.trans_lt sm))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hr le (neg_nonpos.mpr p.m_pos.le)) a.le)
    unfold R c
    rw [Real.div_rpow (by norm_num) sp.le, Real.rpow_neg sp.le,div_inv_eq_mul,
      sqrt_eq_rpow,←Real.rpow_mul kp.le, show (1/2:ℝ)*p.m = p.m/2 by ring,mul_assoc]
  have t (i j) : R*(if f j = f i then (1:ℝ) else 0) - D -
      R*(if j = i then 1 else 0) ≤ p.potential ‖x i-x j‖ := by
    by_cases e : j = i
    · subst j
      simpa only [ite_true,mul_one] using (show R-D-R ≤ p.potential ‖x i-x i‖ by linarith [low (x i-x i)])
    rw [ite_eq_right e]
    split
    next a =>
      have h := close _ (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne (Ne.symm e)))) (d i j a)
      linarith
    next => linarith [low (x i-x j)]
  have s := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => t i j))
  simp only [sum_sub_distrib,←mul_sum,Finset.sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at s
  have w : 2*D*k ≤ R := by
    have x := rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ k)
      (show (2:ℝ) ≤ p.m/2 by linarith [p.hn,p.hm])
    rw [Real.rpow_two] at x
    apply le_trans _ (mul_le_mul_of_nonneg_left x pos.le)
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp b) kp.le]
  rw [rpow_add kp,rpow_one,←HF_energy p.n_gt p.hm,HF]
  have eq : R = c*(k:ℝ)^(p.m/2) := rfl
  unfold Powers.potential at s
  linarith [mul_le_mul_of_nonneg_left g rp.le,mul_le_mul_of_nonneg_right w kp.le,
    congrArg (fun a => a*(k:ℝ)) eq]




theorem cell_energy (p : Powers) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (k : ℕ) (z : Plane) (L : ℝ), 0 < L → L ≤ 1 →
      ∀ x : Fin k → Plane, Function.Injective x → (∀ i, x i ∈ Local.square z L) →
        c*(k:ℝ)^(1+p.m/2)-C*k ≤ Gen.energy p.m p.n x := by
  obtain ⟨c,hc,e⟩ := high_energy p
  obtain ⟨k₀,a⟩ := eventually_atTop.mp e
  obtain ⟨D,hD,l⟩ := global_lower p
  let K := (k₀:ℝ)+1
  let C := c*K^(p.m/2)+D*K
  have cp : 0 < C := by unfold C K; positivity
  refine ⟨c,C,hc,cp,?_⟩
  intro k z L hl le x inj i
  by_cases b : k₀ ≤ k
  · exact (sub_le_self _ (by positivity)).trans (a _ b z L hl le _ inj i)
  have t : (k:ℝ) ≤ K := by
    have := Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_ge b)
    unfold K
    linarith
  have s := sum_le_sum (s:=univ) (fun i : Fin k => fun _ =>
    sum_le_sum (s:=univ) (fun j : Fin k => fun _ => l (x i - x j)))
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Powers.potential] at s
  have f := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg k) t (half_pos p.m_pos).le)
    (by positivity : 0 ≤ c*k)
  have g := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ D*k)
  rw [rpow_add' (Nat.cast_nonneg k) (show 1+p.m/2 ≠ 0 by linarith [p.m_pos]),rpow_one,
    ←HF_energy p.n_gt p.hm,HF]
  unfold C
  linarith [mul_nonneg hD.le (sq_nonneg (k:ℝ))]

end SunHu.Spec

