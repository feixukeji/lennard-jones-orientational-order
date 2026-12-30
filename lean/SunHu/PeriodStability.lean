import SunHu.PeriodPassage

/-! For each fixed period the image attraction costs at most a
quadratic amount. This suffices to start the moment estimate. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Real Topology Finset
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

theorem dcy_shift {q : ℝ} (p : 0 ≤ q) {R : ℝ} (hr : 0 ≤ R)
    {v : Plane} (h : ‖v‖ ≤ R) (w : Plane) :
    dcy q (v-w) ≤ (1+R)^q * dcy q w := by
  have e : 1+‖w‖ ≤ (1+R)*(1+‖v-w‖) := by
    have f := norm_le_norm_sub_add w v
    rw [norm_sub_rev] at f
    nlinarith [mul_nonneg hr (norm_nonneg (v-w))]
  have k := rpow_le_rpow_of_nonpos (by positivity) e (neg_nonpos.mpr p)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity : 0 ≤ 1+R), inv_mul_le_iff₀ (by positivity)] at k
  exact k

theorem image_lower (p : Powers) (c : Cell) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ c.W.carrier, ∀ y ∈ c.W.carrier,
      -K ≤ imageV p c.R (x-y) := by
  obtain ⟨D,dp,d⟩ := GB.V_ge p.n_gt p.hm
  let f := fun i : Shift => dcy p.n (triPoint c.R i.val)
  have sm : Summable f := (summable_dcy_zero c.pos p.n_gt).subtype _
  let C := D*(1+2*c.R)^p.n
  have r := c.pos
  have cp : 0 < C := by unfold C; positivity
  have nn : 0 ≤ ∑' i, f i := tsum_nonneg (fun _ => (dcy_pos _ _).le)
  refine ⟨1+C*∑' i, f i,by positivity,?_⟩
  intro x hx y hy
  have b := (norm_sub_le x y).trans (show ‖x‖+‖y‖ ≤ 2*c.R by
    linarith [c.outside x hx,c.outside y hy])
  have j (i : Shift) : -(C*f i) ≤ p.potential ‖x-y-triPoint c.R i.val‖ := by
    apply le_trans _ (d _)
    unfold C
    rw [neg_le_neg_iff,mul_assoc]
    exact mul_le_mul_of_nonneg_left (dcy_shift p.n_pos.le (by positivity) b _) dp.le
  have k : Summable fun i : Shift => p.potential ‖x-y-triPoint c.R i.val‖ :=
    (summable_V p.n_gt p.hm c.pos (x-y)).subtype _
  have u := (sm.mul_left C).neg.tsum_le_tsum j k
  rw [tsum_neg,tsum_mul_left] at u
  exact (neg_le_neg (le_add_of_nonneg_left zero_le_one)).trans u

theorem corr_lower (p : Powers) (c : Cell) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Config,
      -K*((c.W.points X).card:ℝ)^2 ≤ correction p c.R c.W X := by
  obtain ⟨K,k,h⟩ := image_lower p c
  refine ⟨K/2,by positivity,?_⟩
  intro X
  let B := c.W.points X
  have b (x) (a : x ∈ B) := ((Window.mem_points _ _ _).mp a).2
  have e := sum_le_sum (s:=B) fun x hx => sum_le_sum (s:=B)
    fun y hy => h _ (b _ hx) _ (b _ hy)
  simp only [sum_const,nsmul_eq_mul] at e
  unfold correction pairs
  unfold B at e
  linarith

theorem blank_out (D : Window) : blank.out D.carrier = blank :=
  fresh_out (fun _ h => (Set.notMem_empty _ h).elim)

theorem cell_weight_bound (p : Powers) (c : Cell) {β : ℝ} (hb : 0 < β) (μ : ℝ) :
    ∃ K : ℝ, ∀ k : ℕ, ∀ x : Fin k → Plane, Function.Injective x →
      (∀ i, x i ∈ c.W.carrier) →
      weight p c.R β μ c.W (blank.add x) ≤ ENNReal.ofReal (exp (K-(k:ℝ)^2)) := by
  obtain ⟨z,L,l,inc⟩ := square_enclosure c.W
  obtain ⟨C,cp,bc⟩ := corr_lower p c
  obtain ⟨B,_,e⟩ := stable p z l (u:=C+2/β) (by positivity)
  refine ⟨(β*(B+μ))^2,?_⟩
  intro k x hx b
  have i := mul_le_mul_of_nonneg_left (e k x hx (fun i => inc (b i))) hb.le
  have t := bc (blank.add x)
  have a := (assembled c.W blank b).1
  have u := labels p c.W blank hx b
  rw [blank_out] at a u
  have o : outerV p.m p.n x blank = 0 := by
    unfold outerV
    let : IsEmpty blank.1 := ⟨fun x => Set.notMem_empty _ x.2⟩
    simp
  rw [o,add_zero] at u
  rw [a,card_im hx,Fintype.card_fin] at t
  rw [weight,factor,u,a,card_im hx,Fintype.card_fin,
    ←ENNReal.ofReal_mul (exp_pos _).le,←exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  rw [mul_sub,←mul_assoc,mul_add,mul_div_cancel₀ _ hb.ne'] at i
  linarith [mul_le_mul_of_nonneg_left t hb.le,sq_nonneg (β*(B+μ)-k),sq_nonneg (β*(B+μ)+k)]




open SunHu.Unordered

theorem Z_bounds (p : Powers) (c : Cell) {β : ℝ} (hb : 0 < β) (μ : ℝ) :
    let Z := base c.W.carrier blank (weight p c.R β μ c.W)
    1 ≤ Z ∧ Z ≠ ⊤ := by
  intro Z
  obtain ⟨K,b⟩ := cell_weight_bound p c hb μ
  constructor
  · apply mass_empty c.W (f:=fun _ x => weight p c.R β μ c.W (blank.add x))
    intro x
    have t : blank.add x = blank := by
      apply Config.ext'
      simp [Config.add]
    have a : c.W.points blank = ∅ := by ext z; rw [Window.mem_points]; simp [blank]
    rw [t]
    simp [weight,Spec.factor,Cutoff.energy,correction,pairs,a]
  · have t := mass_const_mul c.W (fun _ _ => 1) (a:=ENNReal.ofReal (exp K))
      ENNReal.ofReal_ne_top
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (size_ne c.W))
    unfold size
    rw [←t]
    apply mass_mono (f:=fun _ x => weight p c.R β μ c.W (blank.add x))
    intro k x h e
    rw [mul_one]
    exact (b k x h e).trans (ENNReal.ofReal_le_ofReal
      (exp_le_exp.mpr (sub_le_self _ (sq_nonneg _))))

theorem InCell.finite_second {p : Powers} {c : Cell} {β μ : ℝ} {Q : Measure Config}
    (h : InCell p β μ c Q) (hb : 0 < β) (r : 40 ≤ c.R) :
    Integrable (fun X => N X^2) Q := by
  obtain ⟨Z,z,_,eq⟩ := h
  obtain ⟨K,b⟩ := cell_weight_bound p c hb μ
  let f := fun X => ENNReal.ofReal (N X ^ 2)
  have mf : Measurable f := (meas_N.pow_const _).ennreal_ofReal
  have inc : (tile 1).carrier ⊆ c.W.carrier :=
    (tile 1).bounded.trans ((Metric.closedBall_subset_closedBall
      (by change 2*1 ≤ c.R/4; linarith)).trans c.inside)
  have identity (X) : f (X.inn c.W.carrier) = f X := by
    have e : (tile 1).points (X.inn c.W.carrier) = (tile 1).points X := by
      ext x
      simp only [Window.mem_points,Config.inn_carrier,Set.mem_inter_iff]
      exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,inc e.2⟩,e.2⟩⟩
    unfold f N
    rw [e]
  have j := eq f mf
  simp_rw [identity] at j
  refine ⟨(meas_N.pow_const _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_of_nonneg (sq_nonneg _)]
  change ∫⁻ X, f X ∂Q < ⊤
  rw [j]
  refine (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr z.ne') ?_).lt_top
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (a:=ENNReal.ofReal (exp K))
    ENNReal.ofReal_ne_top (size_ne c.W))
  unfold size
  rw [←mass_const_mul _ _ ENNReal.ofReal_ne_top]
  apply mass_mono (f:=fun _ x => weight p c.R β μ c.W (blank.add x)*f (blank.add x))
  intro k x inj hx
  have a := (assembled c.W blank hx).1
  rw [blank_out] at a
  have n : N (blank.add x) ≤ k := by
    unfold N
    have u : (tile 1).points (blank.add x) ⊆ c.W.points (blank.add x) := by
      intro y m
      obtain ⟨g,t⟩ := (Window.mem_points _ _ _).mp m
      exact (Window.mem_points _ _ _).mpr ⟨g,inc t⟩
    have t := card_le_card u
    rw [a,card_im inj,Fintype.card_fin] at t
    exact_mod_cast t
  have a' := (pow_le_pow_left₀ (count_nonneg _) n 2).trans
    (show (k:ℝ)^2 ≤ exp ((k:ℝ)^2) by linarith [add_one_le_exp ((k:ℝ)^2)])
  apply (mul_le_mul' (b _ _ inj hx) (ENNReal.ofReal_le_ofReal a')).trans
  rw [←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,sub_add_cancel,mul_one]

end SunHu.Period

