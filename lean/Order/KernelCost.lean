import Order.VolumeKernel

noncomputable section
open MeasureTheory LJ Finset
open scoped ENNReal Classical
namespace Orient.Thin.Cluster

private lemma volume_cost {n k : ℕ} {p : Period} {T : ℝ} (hp : 4 < p.L) (hT : 0 < T)
    (hk : (k:ℝ) ≤ T*p.L^2) (hn : 1 ≤ (n:ℝ)) :
    (n:ℝ≥0∞) * n * (ENNReal.ofReal ((n:ℝ)^n * n * cost^(n+1)) * (1 + volume p.domain)) +
      ENNReal.ofReal ((n:ℝ) * k) * ENNReal.ofReal ((n:ℝ)^n * (n * (leafCost 1)^n)) +
      ENNReal.ofReal ((n:ℝ)^n * cost^n) * volume p.domain ≤
      ENNReal.ofReal ((n:ℝ)^n * (n:ℝ)^3 * (leafCost 1)^n * (2*cost+T+2) * p.L^2) := by
  have hc := cost_pos
  have hl := leafCost_pos 1
  have hpow : cost^n ≤ (leafCost 1)^n := by
    apply pow_le_pow_left₀ hc.le
    norm_num [leafCost]
    linarith
  have ha := disc_area hp
  have hv : (volume p.domain).toReal ≤ 2*p.L^2 := (le_add_of_nonneg_left zero_le_one).trans ha
  have h2 : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ hn (by decide)
  have h3 : 1 ≤ (n:ℝ)^3 := one_le_pow₀ hn
  rw [← ENNReal.ofReal_toReal p.bounded_domain.measure_lt_top.ne, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_natCast]
  simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_succ cost]
  let C := (n:ℝ)^n * (leafCost 1)^n
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ (n:ℝ)*n * ((n:ℝ)^n * n * ((leafCost 1)^n * cost) * (2*p.L^2)) +
        (n:ℝ)*(T*p.L^2) * ((n:ℝ)^n * (n * (leafCost 1)^n)) +
        (n:ℝ)^n * (leafCost 1)^n * (2*p.L^2) := by gcongr
    _ = C * ((n:ℝ)^3 * (2*cost) + (n:ℝ)^2*T + 1*2) * p.L^2 := by unfold C; ring
    _ ≤ C * ((n:ℝ)^3 * (2*cost) + (n:ℝ)^3*T + (n:ℝ)^3*2) * p.L^2 := by gcongr
    _ = _ := by unfold C; ring

theorem volume_integral {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {p : Period} {T : ℝ} (hp : 4 < p.L) (hT : 0 < T) (hk : (k:ℝ) ≤ T*p.L^2)
    (a : ι) (x : Plane) :
    let n := Fintype.card ι
    Measurable (volumeKernel p k a x) ∧
    (∫⁻ y, ENNReal.ofReal (volumeKernel p k a x y) ∂productLaw p ι) ≤
      ENNReal.ofReal ((n:ℝ)^n * (n:ℝ)^3 * (leafCost 1)^n * (2*cost+T+2) * p.L^2) := by
  intro n
  let _ : Nonempty ι := ⟨a⟩
  let W := fun y : ι → Plane => forestSum (kernel6 p y) {a} (univ.erase a)
  let R := fun y : ι → Plane => reach p y x
  let P := fun y : ι → Plane => pinSum (kernel6 p y)
  have mK {f g : (ι → Plane) → Plane} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun y => K6 p (f y) (g y)) := by
    simpa only [Function.comp_def] using (K6_meas p).comp (hf.prodMk hg)
  have mF (U V : Finset ι) : Measurable (fun y : ι → Plane => forestSum (kernel6 p y) U V) :=
    measurable_fun_sum _ fun f _ => measurable_fun_prod _ fun i _ =>
      mK (measurable_pi_apply i) (measurable_pi_apply (f i))
  have mR : Measurable R :=
    measurable_const.min (measurable_fun_sum _ fun i _ => mK (measurable_pi_apply i) measurable_const)
  have mW : Measurable W := mF _ _
  have mP : Measurable P := measurable_fun_sum _ fun _ _ => mF _ _
  have mU : Measurable (fun y => (n:ℝ) * k * (W y * R y)) :=
    (mW.mul mR).const_mul _
  refine ⟨((mP.mul mR).add mU).add mW, ?_⟩
  have hP : (∫⁻ y, ENNReal.ofReal (P y * R y) ∂productLaw p ι) ≤
      (n:ℝ≥0∞) * n * (ENNReal.ofReal ((n:ℝ)^n * n * cost^(n+1)) * (1 + volume p.domain)) := by
    let F := fun (e : ι × ι) (y : ι → Plane) =>
      forestSum (kernel6 p y) {e.1,e.2} (univ \ {e.1,e.2})
    have eq (y) : ENNReal.ofReal (P y * R y) = ∑ e, ENNReal.ofReal (F e y * R y) := by
      unfold P pinSum
      rw [sum_mul]
      exact ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg (forest_nonneg (fun _ _ => (K6_pos _ _ _).le) _ _) (reach_pos p y x).le
    simp_rw [eq]
    rw [lintegral_finsetSum _ (f := fun e y => ENNReal.ofReal (F e y * R y))
      (fun e _ => ((mF {e.1,e.2} (univ \ {e.1,e.2})).mul mR).ennreal_ofReal)]
    refine (sum_le_card_nsmul _ _ _ (fun e _ => two_pin_integral hp e.1 e.2 x)).trans ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul]
  have hW : (∫⁻ y, ENNReal.ofReal (W y * R y) ∂productLaw p ι) ≤
      ENNReal.ofReal ((n:ℝ)^n * (n * (leafCost 1)^n)) := by
    let z : Args 1 := fun _ => x
    let o : Fin 1 → Op 1 := fun _ => (0, none)
    have ht : tree (some p) z o = 1 := by simp [tree, filter_singleton]
    have h := marked_integral hp (by decide : 0 < 1) z o a
    simp only [ht, mul_one, pow_one] at h
    simpa [marked, touched, List.ofFn_succ, z, o, W, R, n] using h
  have split (y) : ENNReal.ofReal (volumeKernel p k a x y) ≤
      ENNReal.ofReal (P y * R y) + ENNReal.ofReal ((n:ℝ) * k * (W y * R y)) +
      ENNReal.ofReal (W y) :=
    ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_add_le _)
  refine (lintegral_mono split).trans ?_
  rw [lintegral_add_right _ mW.ennreal_ofReal, lintegral_add_right _ mU.ennreal_ofReal]
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ (n:ℝ) * k by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (add_le_add (add_le_add hP (mul_le_mul_right hW _)) (forest_integral hp a)).trans
    (volume_cost hp hT hk (Nat.one_le_cast.mpr Fintype.card_pos))

end Orient.Thin.Cluster
