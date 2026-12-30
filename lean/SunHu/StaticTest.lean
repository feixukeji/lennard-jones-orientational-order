import SunHu.StaticCharge

/-! Translation of the interior block and an exponential DLR test.
No passage to a density derivative or pressure smoothness is used. -/
open LJ LJ.Low LJ.Local LJ.LowStatement MeasureTheory Filter Topology Real Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Thermal
variable {p : Powers} {P : Measure Config} {β μ q : ℝ}

theorem block_nn (l q : ℝ) (s : ℕ) (Y : Config) :
    0 ≤ block l q s Y := (Rigid.error_weight l q).total_nn _ _

theorem block_decompose (l q : ℝ) (s : ℕ) (X : Config) :
    block l q s X = ∑ i ∈ range s, ∑ j ∈ range s,
      strain l q (X.shift (-Local.dg (margin l)+ -SunHu.grid i j)) := by
  rw [block,Rigid.total,tile_sum _ (Rigid.error_weight l q).shift]
  simp only [interior,Config.shift_shift]
  rfl

theorem block_meas (l q : ℝ) (s : ℕ) : Measurable (block l q s) := by
  rw [funext (block_decompose l q s)]
  exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    (strain_meas _ _).comp (Config.measurable_shift' _)

theorem block_mean (g : GibbsState p.m p.n β μ P) (st : Stationary P) (bp : 0 < β)
    (l : ℝ) (b : 0 ≤ q) (s : ℕ) :
    Integrable (block l q s) P ∧
    (∫ X, block l q s X ∂P) = (∫ X, strain l q X ∂P)*s^2 := by
  let := g.prob
  have n := (count_L2 (p:=p) g st bp).integrable (by norm_num)
  have a : Integrable (strain l q) P := by
    apply (n.const_mul (q^2)).mono' (strain_meas l q).aestronglyMeasurable
    refine ae_of_all _ fun X => ?_
    rw [Real.norm_of_nonneg ((strain_bounds l b X).1)]
    simpa only [Count,N,Nat.cast_one] using (strain_bounds l b X).2
  have mp (z) : MeasurePreserving (Config.shift z) P P :=
    ⟨Config.measurable_shift' _,st.shift _⟩
  have m (z) : Integrable (fun X => strain l q (X.shift z)) P :=
    (mp z).integrable_comp_of_integrable a
  have e (z) : (∫ X, strain l q (X.shift z) ∂P) = ∫ X, strain l q X ∂P := by
    rw [← integral_map (mp z).measurable.aemeasurable (strain_meas l q).aestronglyMeasurable,
      st.shift]
  rw [funext (block_decompose l q s)]
  have t (i : ℕ) := integrable_finsetSum (range s) fun j _ =>
    m (-Local.dg (margin l)+ -SunHu.grid i j)
  refine ⟨integrable_finsetSum _ fun i _ => t i,?_⟩
  rw [integral_finsetSum _ fun i _ => t i]
  simp_rw [integral_finsetSum (range s) (fun j _ => m _),e,sum_const,card_range,nsmul_eq_mul]
  ring

/-- Entropy inequality on the original specification, for any nonnegative
integrable interior observable and a comparison function on each sector. -/
theorem dlr_test (A : Pairs p) (g : GibbsState p.m p.n β μ P) (bp : 0 < β)
    {D L C Z : ℝ} (dp : 0 < D)
    (d : ∀ v : Plane, -(D*dcy p.n v) ≤ Gen.V p.m p.n ‖v‖) (lp : 0 < L)
    {f : Config → ℝ} (m : Measurable f) (i : Integrable f P) (nn : ∀ X, 0 ≤ f X)
    {W : (k : ℕ) → (Fin k → Plane) → ℝ}
    (bound : poissonInt (Local.square 0 L) (fun k x => ENNReal.ofReal (exp (W k x))) ≤
      ENNReal.ofReal (exp (C-L^2)))
    (compare : ∀ (S : Config) (k : ℕ) (x : Fin k → Plane), Function.Injective x →
      (∀ j, x j ∈ Local.square 0 L) →
      -β*(Gen.energy p.m p.n x-μ*k)+f ((S.out (Local.square 0 L)).add x) ≤ Z + W k x)
    {B : ℝ} (b : 0 ≤ B) (cost : (∫⁻ X, GB.attr D p.n L X ∂P) ≤ ENNReal.ofReal B) :
    (∫ X, f X ∂P) + lX p.m p.n β μ (L-3) ≤ C+Z+β*B := by
  let := g.prob
  let a := fun X => ENNReal.ofReal (f X)
  let u := fun X => ENNReal.ofReal β * GB.attr D p.n L X
  let c := lX p.m p.n β μ (L-3) - C-Z
  have ma : Measurable a := m.ennreal_ofReal
  have mu : Measurable u := (GB.measurable_attr D p.n L).const_mul _
  let F := fun X => if u X = ⊤ then 0 else ENNReal.ofReal (exp ((a X).toReal-(u X).toReal+c))
  have mf : Measurable F := Measurable.ite (mu (measurableSet_singleton ⊤)) measurable_const
    (measurable_exp.comp ((ma.ennreal_toReal.sub mu.ennreal_toReal).add_const c)).ennreal_ofReal
  have test : (∫⁻ X, F X ∂P) ≤ 1 := by
    apply GB.dlr_le g lp mf (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top bound
    intro S k
    filter_upwards [Local.ae_injective k] with x hx h
    let Y := S.out (Local.square 0 L)
    let r := Y.add x
    by_cases top : u r = ⊤
    · change _ * (_ * F r) ≤ _
      rw [show F r = 0 by unfold F;rw [ite_eq_left top],mul_zero,mul_zero]
      exact zero_le
    have e : u r = ENNReal.ofReal β * ∑ i, GB.nbr D p.n Y (x i) := by
      unfold u r Y
      rw [GB.attr_add D p.n S hx h]
    have w : ∑ i, GB.nbr D p.n Y (x i) ≠ ⊤ := by
      intro k
      rw [e,k,ENNReal.mul_top (ENNReal.ofReal_pos.mpr bp).ne'] at top
      exact top rfl
    have ho := GB.outer_ge d dp w
    apply le_trans _ (mul_le_mul_left (Ref.partOut_lower p.n_gt p.hm bp A.ground_bound μ lp.le S) _)
    have z : F r = ENNReal.ofReal (exp (f r-β*(∑ i, GB.nbr D p.n Y (x i)).toReal+c)) := by
      unfold F a
      rw [ite_eq_right top,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal bp.le,
        ENNReal.toReal_ofReal (nn r)]
    change _ * (LowStatement.boltz p.m p.n β μ Y x * F r) ≤ _
    rw [z,LowStatement.boltz,←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,
      ←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,←ENNReal.ofReal_mul (exp_pos _).le,←exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    have v := compare S k x hx h
    change -β*(_-μ*k)+f r ≤ _ at v
    unfold c
    linarith [mul_le_mul_of_nonneg_left ho bp.le]
  have h₁ := Local.mean_le ma mu (fun _ => ENNReal.ofReal_ne_top) (c:=c) test
  have h₂ : (∫⁻ X, u X ∂P) ≤ ENNReal.ofReal (β*B) := by
    rw [ENNReal.ofReal_mul bp.le]
    unfold u
    rw [lintegral_const_mul _ (GB.measurable_attr _ _ _)]
    exact mul_le_mul_right cost _
  have h₃ := ENNReal.toReal_mono (by finiteness)
    (h₁.trans (add_le_add_left h₂ (ENNReal.ofReal (-c))))
  unfold a at h₃
  rw [←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ nn),
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (integral_nonneg nn),ENNReal.toReal_ofReal (mul_nonneg bp.le b),
    ENNReal.toReal_ofReal',ENNReal.toReal_ofReal'] at h₃
  have v : max c 0 - max (-c) 0 = c := by rcases le_total 0 c with e|e <;> simp [max_def] <;> split_ifs <;> linarith
  unfold c at v h₃
  linarith

end SunHu.Thermal
