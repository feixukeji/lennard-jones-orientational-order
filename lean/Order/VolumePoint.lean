import Order.VolumeKernel
import Order.SameWindow
import Order.FieldFactor

/-! The costs of changing the image terms at fixed particle positions.
After removing the images, the coefficients for two different tori agree.
This comparison takes place before passing to continuous priorities. -/
noncomputable section
open LJ Finset Filter Topology
open scoped Classical
namespace Orient.Thin.Cluster

variable {w : Window} {η β μ C D B R : ℝ} {p : Period} {z : Plane} {k : ℕ}
  {ι : Type} {x : Args k} {y : ι → Plane}

private lemma edge_tiny (h : ImageEstimate w C)
    (hp : 4 < p.L) (hb : 0 < β) (hr : 4*R < p.L)
    (hy : ∀ i, y i ∈ Metric.ball z R) (e : ι × ι) :
    edgeMultiplier w β p y e ∈ Set.Icc (0:ℝ) 1 ∧
      |edgeMultiplier w β p y e - 1| ≤ C*β/p.L^6 := by
  obtain ⟨s,b,_⟩ := h p hp _ (in_disc hr (hy e.1) (hy e.2))
  have hsign := mul_nonpos_of_nonneg_of_nonpos (half_pos hb).le s
  refine ⟨⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr hsign⟩,(exp_gap hsign).trans ?_⟩
  rw [abs_mul,abs_of_pos (half_pos hb)]
  exact (mul_le_mul (by linarith : β/2 ≤ β) b (abs_nonneg _) hb.le).trans_eq (by ring)

private lemma image_link [DecidableEq ι] (hd : 0 < D) (budget : PairBudget w D)
    (hc : 0 < C) (h : ImageEstimate w C) (hp : 4 < p.L) (hb : 1 ≤ β)
    (hr : 4*R < p.L) (hy : ∀ i, y i ∈ Metric.ball z R) (x : Args k)
    (E : Finset (ι × ι)) (i j : ι) (hne : i ≠ j) :
    let Y := p.fold ∘ y
    Link (support (1/2) p x Y i) (support (1/2) p x Y j)
      (modifyLink (edgeMultiplier w β p y) E (link w β p Y) i j)
      (Real.exp ((D+2*C)*β) * kernel6 p Y i j) := by
  intro Y
  have hb' := zero_lt_one.trans_le hb
  have a := edge_tiny h hp hb' hr hy
  have old : Link (support (1/2) p x Y i) (support (1/2) p x Y j) (link w β p Y i j)
      (Real.exp (D*β) * kernel6 p Y i j) := by
    obtain ⟨l,r⟩ := budget hp hb (Y j) (Y i)
    unfold kernel6
    rw [K6_symm]
    refine ⟨l,fun h => r ?_⟩
    rw [d_symm]
    linarith [overlap_near hne h]
  have u (e) : 1-edgeMultiplier w β p y e ≤ C*β/p.L^6 :=
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (a e).2)
  have hh := discount_link old (fun e => (a e).1) (by positivity : 0 ≤ C*β/p.L^6)
    (u _) (u _) E
  have l : 1+d p (Y i) (Y j) ≤ p.L := by
    rw [show d p (Y i) (Y j) = _ from d_fold_both p (y i) (y j),
      flat_ball hr (hy i) (hy j)]
    linarith [in_disc hr (hy i) (hy j)]
  have h₁ : C*β/p.L^6 ≤ C*β*kernel6 p Y i j := by
    unfold kernel6 K6
    rw [← div_eq_mul_inv]
    have := d_nonneg p (Y i) (Y j)
    gcongr
  have h₂ : Real.exp (D*β) + 2*(C*β) ≤ Real.exp ((D+2*C)*β) := by
    rw [add_mul,Real.exp_add]
    have e := Real.add_one_le_exp (2*C*β)
    have u := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ D*β)
    nlinarith [mul_le_mul_of_nonneg_left e (Real.exp_pos (D*β)).le,
      mul_le_mul_of_nonneg_right u (show 0 ≤ 2*C*β by positivity)]
  have v := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ kernel6 p Y i j from (K6_pos _ _ _).le)
  have le : Real.exp (D*β)*kernel6 p Y i j + 2*(C*β/p.L^6) ≤
      Real.exp ((D+2*C)*β)*kernel6 p Y i j := by linarith
  exact ⟨hh.1.trans le,fun h => (hh.2 h).trans le⟩

def torusTensor [Fintype ι] [DecidableEq ι] (w : Window) (β μ η : ℝ) (p : Period)
    (y : ι → Plane) (m : ℕ) (a : ι) : SectorFn k :=
  tensor (gasWeight w β μ p (p.fold ∘ y)) a (rankFamily w β η p y m)

def stepCost [Fintype ι] [DecidableEq ι] (p : Period) (C J β : ℝ)
    (a : ι) (v : Plane) (k : ℕ) (y : ι → Plane) :=
  let n := Fintype.card ι
  n * (J * Real.exp (-2*β))^n * (C*β/p.L^6) * volumeKernel p k a v (p.fold ∘ y)

lemma step_locations {u : Step k} (h : ∀ i, dist (x i) z < R-3)
    (room : Room η p x [u]) :
    (∀ i, x i ∈ Metric.ball z R) ∧ (∀ i, (x+shift u) i ∈ Metric.ball z R) ∧
    (∀ i, dist ((x+shift u) i) z < R-3+1/4) := by
  have a (i) : dist ((x+shift u) i) z < R-3+1/4 := by
    have e : dist ((x+shift u) i) (x i) ≤ ‖shift u‖ := by
      rw [dist_eq_norm,Pi.add_apply,add_sub_cancel_left]; exact norm_le_pi_norm _ _
    have l : ‖shift u‖ < 1/4 := by simpa [radius] using room.1
    linarith [h i,dist_triangle ((x+shift u) i) (x i) z]
  exact ⟨fun i => Metric.mem_ball.mpr (by linarith [h i]),
    fun i => Metric.mem_ball.mpr (by linarith [a i]),a⟩

def RankEstimate (w : Window) (η C J : ℝ) :=
  ∀ {p : Period}, 4 < p.L → ∀ {β μ : ℝ}, 8 ≤ β → μ ≤ w.hi →
    ∀ {z : Plane} {R : ℝ}, 4*R < p.L → ∀ {k : ℕ} {x : Args k} {u : Step k},
    (∀ i, dist (x i) z < R-3) → Room η p x [u] →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {y : ι → Plane},
      (∀ i, y i ∈ Metric.ball z R) → Function.Injective y →
      ∀ (m : ℕ) (a : ι) (A : Finset (Fin k)),
      |endpoints u (imageTensor w β μ η p y m a) x A -
        endpoints u (torusTensor w β μ η p y m a) x A| ≤
        stepCost p C J β a (x u.1.1) k y

theorem rank_estimate (w : Window) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ →
      ∃ C J : ℝ, 0 < C ∧ 0 < J ∧ RankEstimate w η C J := by
  obtain ⟨C,hC,h⟩ := images_bound w
  obtain ⟨B,D,c⟩ := constants w
  have hB := c.hB
  have hD := c.hD
  let P := D+2*C
  have hP : 0 < P := by unfold P; positivity
  let M := B+P+2
  obtain ⟨η₀,h₀,reg⟩ := activity_control w (show 0 < M by unfold M; positivity)
  refine ⟨η₀,h₀,fun η he hs => ?_⟩
  obtain ⟨J,hJ,ctrl⟩ := reg η he hs
  refine ⟨C,J,hC,hJ,?_⟩
  intro p hp β μ hb hm z R hr k x u hx room ι _ _ y hy hi m a A
  let _ : Nonempty ι := ⟨a⟩
  let Y := p.fold ∘ y
  have hinj : Function.Injective Y := fun i j e => hi (p.small_inj (ball_fit z hr) (hy i) (hy j) e)
  have hY (i) : Y i ∈ p.domain := p.fold_mem _
  have hb' : 0 < β := by linarith
  have stab := gas_stable c.stable hp hb'.le hm hinj hY univ
  have hh := edge_tiny (w := w) h hp hb' hr hy
  obtain ⟨l,r,_⟩ := step_locations hx room
  obtain ⟨f₀,f₁,f₂⟩ := field_step (w := w) h hC hp hb' hr l r hy A
  have hK (i j) : 0 ≤ kernel6 p Y i j := (K6_pos _ _ _).le
  have pay := image_step (F := rankFamily w β η p y m)
    (d := fun i => reach p Y (x i)) (q := u) stab hK
    (Real.one_le_exp_iff.mpr (mul_nonneg hP.le hb'.le))
    (fun e => (hh e).1) (fun e => (hh e).2)
    (image_link (w := w) c.hD c.budget hC h hp (by linarith) hr hy x)
    (mul_pos hJ (Real.exp_pos (-M*β))) (fun i => reach_pos _ _ _)
    (fun i => ctrl hp hb room (by simp) Y hY i A) a (fieldMultiplier w β p y) f₀ f₁ f₂
  have eq : J * Real.exp (-M*β) * Real.exp (B*β) * Real.exp (P*β) = J * Real.exp (-2*β) := by
    rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 2; unfold M; ring
  dsimp only at pay
  rw [eq] at pay
  exact pay

private lemma torus_limit {n : ℕ} {y : Args (n+1)} (w : Window) (β μ : ℝ)
    {u : Step k} (he : 0 < η) (hr : 4*R < p.L) (room : Room η p x [u])
    (hy : ∀ i, y i ∈ Metric.ball z R) (hi : Function.Injective y) (A : Finset (Fin k)) :
    Tendsto (fun m => endpoints u (torusTensor w β μ η p y m 0) x A) atTop
      (𝓝 (endpoints u (rootedFn w β μ η p (p.fold ∘ y)) x A)) := by
  have hy' : Function.Injective (p.fold ∘ y) :=
    fun i j e => hi (p.small_inj (ball_fit z hr) (hy i) (hy j) e)
  refine delta_tendsto (L := [u]) (f := fun m => torusTensor w β μ η p y m 0)
    (g := rootedFn w β μ η p (p.fold ∘ y)) (x := x) (A := A) fun v hv U => ?_
  have inj := (separated_nearby he (room.2 v hv)).self_of_nhds
  exact rooted_limit (a := 0) (B := univ.erase 0)
    (f := approx w β μ η p v U (p.fold ∘ y)) (g := weights w β μ η p v U (p.fold ∘ y))
    fun T _ => approx_limit _ _ _ _ _ inj hy' (fun i => p.fold_mem (y i)) T

theorem point_gap {J : ℝ} (h : RankEstimate w η C J) (he : 0 < η)
    {q : Period} {n : ℕ} {y : Args (n+1)} {u : Step k}
    (hp : 4 < p.L) (hq : 4 < q.L) (hb : 8 ≤ β) (hm : μ ≤ w.hi)
    (hr : 4*R < p.L) (hs : 4*R < q.L) (hx : ∀ i, dist (x i) z < R-3)
    (r : Room η p x [u]) (s : Room η q x [u])
    (hy : ∀ i, y i ∈ Metric.ball z R) (hi : Function.Injective y) (A : Finset (Fin k)) :
    |endpoints u (rootedFn w β μ η p (p.fold ∘ y)) x A -
      endpoints u (rootedFn w β μ η q (q.fold ∘ y)) x A| ≤
      stepCost p C J β 0 (x u.1.1) k y + stepCost q C J β 0 (x u.1.1) k y := by
  apply le_of_tendsto ((torus_limit w β μ he hr r hy hi A).sub
    (torus_limit w β μ he hs s hy hi A)).abs
  refine Eventually.of_forall fun m => ?_
  obtain ⟨x₁,x₂,_⟩ := step_locations hx r
  have e : endpoints u (imageTensor w β μ η p y m 0) x A =
      endpoints u (imageTensor w β μ η q y m 0) x A := by
    rw [endpoints,endpoints,imageTensor_equal w β μ η hp hq hr hs x₂ hy hi,
      imageTensor_equal w β μ η hp hq hr hs x₁ hy hi]
  have a := h hp hb hm hr hx r hy hi m 0 A
  rw [abs_sub_comm,e] at a
  exact (abs_sub_le _ _ _).trans (add_le_add a (h hq hb hm hs hx s hy hi m 0 A))

end Orient.Thin.Cluster
