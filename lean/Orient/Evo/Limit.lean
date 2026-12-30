import Orient.Design.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Recover actual Fréchet regularity of the plane limit from the finite
sector estimates. Work locally on one convex ball, uniformly in the tori.
One more bounded derivative is used for equicontinuity at each order. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete
variable {k : ℕ}

private def coord (i : Fin k) (d : Fin 2) : Sector k →L[ℝ] ℝ :=
  (EuclideanSpace.proj d).comp (ContinuousLinearMap.proj i)

private def differential (f : Sector k → ℝ) (x : Sector k) :=
  ∑ i, ∑ d, part i d f x • coord i d

private lemma differential_eq {x : Sector k} {f : Sector k → ℝ}
    (h : DifferentiableAt ℝ f x) : fderiv ℝ f x = differential f x := by
  apply ContinuousLinearMap.ext
  intro y
  have e : ∑ i, ∑ d, (y i d) •
      (Pi.single i (EuclideanSpace.single d (1:ℝ)) : Sector k) = y := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · ext l
      fin_cases l <;> simp
    · intro i _ ne
      simp [ne.symm]
    · simp
  calc
    _ = fderiv ℝ f x (∑ i, ∑ d, (y i d) •
          (Pi.single i (EuclideanSpace.single d (1:ℝ)) : Sector k)) := by rw [e]
    _ = _ := by
      simp only [differential,sum_apply,smul_apply,
        map_sum,map_smul,part_eq h,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => mul_comm _ _

variable {B : ℝ} {s : Set (Sector k)} {f : ℕ → Sector k → ℝ} {g : Sector k → ℝ}

private def cost (k : ℕ) (B : ℝ) := ∑ i : Fin k, ∑ d : Fin 2, B * ‖coord i d‖

private lemma estimate {x : Sector k} {u : Sector k → ℝ} (h : Jets B x 1 u) :
    ‖fderiv ℝ u x‖ ≤ cost k B := by
  rw [differential_eq (h.1.differentiableAt one_ne_zero)]
  unfold differential cost
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.2 i d).1 (norm_nonneg _)

private lemma local_limit (hs : IsOpen s) (cv : Convex ℝ s)
    (hf : ∀ᶠ n in atTop, ∀ y ∈ s, Jets B y 1 (f n))
    (h : ∀ y ∈ s, Tendsto (fun n => f n y) atTop (𝓝 (g y))) {x} (hx : x ∈ s) :
    ContinuousAt g x ∧
    Tendsto (fun u : ℕ × Sector k => f u.1 u.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  have w : ∀ᶠ n in atTop, ∀ y ∈ s, dist (f n y) (f n x) ≤ cost k B * dist y x := by
    filter_upwards [hf] with n hn y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact cv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hn z hz).1.differentiableAt one_ne_zero)
      (fun z hz => estimate (hn z hz)) hx hy
  have mem : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
  have z : Tendsto (fun y => cost k B * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).dist
      (tendsto_const_nhds (x := x))).const_mul (cost k B)
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ z
    filter_upwards [mem] with y hy
    exact le_of_tendsto ((h y hy).dist (h x hx)) (w.mono fun _ hn => hn y hy)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have t := (z.comp (tendsto_snd (f := (atTop : Filter ℕ)))).add
    ((tendsto_iff_dist_tendsto_zero.mp (h x hx)).comp (tendsto_fst (g := 𝓝 x)))
  rw [add_zero] at t
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t
  filter_upwards [w.prod_mk mem] with u hu
  exact (dist_triangle _ (f u.1 x) _).trans (add_le_add (hu.1 u.2 hu.2) le_rfl)

private lemma part_limit (hs : IsOpen s) (b : 0 ≤ B)
    (hf : ∀ᶠ n in atTop, ∀ y ∈ s, Jets B y 2 (f n))
    (h : ∀ y ∈ s, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (i : Fin k) (d : Fin 2) {x} (hx : x ∈ s) :
    Tendsto (fun n => part i d (f n) x) atTop (𝓝 (part i d g x)) := by
  have mem : ∀ᶠ t in 𝓝 (0:ℝ), line x i d t ∈ s :=
    ((line_smooth x i d).continuous.tendsto 0).eventually (hs.mem_nhds (by simpa))
  refine derivative_limit (fun n => f n ∘ line x i d) (g ∘ line x i d)
    (mem.mono fun t ht => h _ ht) B ?_
  obtain ⟨ε,hε,u⟩ := Metric.eventually_nhds_iff.mp mem
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) hε)] with t ht hε'
  filter_upwards [hf] with n hn
  exact line_error b ht (fun w hw => hn _ (u
    (lt_of_le_of_lt (show dist w 0 ≤ dist t 0 by simpa [Real.dist_eq]) hε')))

/-- Local criterion with pointwise convergence of values only. -/
theorem limit_smooth (hs : IsOpen s) (cv : Convex ℝ s) (b : 0 ≤ B) (m : ℕ)
    (hf : ∀ᶠ n in atTop, ∀ y ∈ s, Jets B y (m+1) (f n))
    (h : ∀ y ∈ s, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    ContDiffOn ℝ m g s := by
  induction m generalizing f g with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (local_limit hs cv hf h hx).1.continuousWithinAt
  | succ m ih =>
    have h₂ := hf.mono fun n hn y hy => (hn y hy).mono le_rfl (by omega : 2 ≤ m+1+1)
    have hp (i d) : ∀ᶠ n in atTop, ∀ y ∈ s, Jets B y (m+1) (part i d (f n)) :=
      hf.mono fun _ hn y hy => ((hn y hy).2 i d).2
    have l (i d) (y) (hy : y ∈ s) := part_limit hs b h₂ h i d hy
    have df (x) (hx : x ∈ s) : HasFDerivAt g (differential g x) x := by
      have u (i d) := local_limit hs cv
        ((hp i d).mono fun _ hn y hy => (hn y hy).mono le_rfl (Nat.succ_pos _))
        (l i d) hx
      have t : Tendsto (fun z : ℕ × Sector k => differential (f z.1) z.2)
          (atTop ×ˢ 𝓝 x) (𝓝 (differential g x)) := by
        unfold differential
        exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun d _ =>
          (u i d).2.smul tendsto_const_nhds
      have t' : ContinuousAt (differential g) x := by
        unfold differential
        exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun d _ =>
          (u i d).1.tendsto.smul tendsto_const_nhds
      have mem : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
      apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := f)
        (f' := fun n => differential (f n)) (g' := differential g) (l := atTop)
      · apply Metric.tendstoUniformlyOnFilter_iff.mpr
        have a := (t'.tendsto.comp tendsto_snd).dist t
        rw [dist_self] at a
        exact fun _ e => a.eventually (gt_mem_nhds e)
      · filter_upwards [h₂.prod_mk mem] with z hz
        have v := (hz.1 z.2 hz.2).1.differentiableAt one_ne_zero
        exact (differential_eq v) ▸ v.hasFDerivAt
      · exact mem.mono h
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (df x hx).differentiableAt.differentiableWithinAt,
      by simp,ContDiffOn.congr (f := differential g) ?_ (fun x hx => (df x hx).fderiv)⟩
    unfold differential
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun d _ =>
      (ih (hp i d) (l i d)).smul contDiffOn_const

theorem plane_smooth {η : ℝ} {V : Correction} (jets : UniformJets η V)
    (values : Values η V) (x : Sector k) (σ : Fin k → Bits)
    (sep : ∀ i j, i ≠ j → η < ‖x i-x j‖) :
    ContDiffAt ℝ 6 (fun y => sector none V σ y Finset.univ) x := by
  obtain ⟨B,L,b,h⟩ := jets
  have s : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → η < ‖y i-y j‖ ∧ ‖y i-y j‖ < ‖x i-x j‖+1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact .of_forall fun _ h => (h e).elim
    exact ((((continuous_apply i).sub (continuous_apply j)).norm.tendsto x).eventually
      (Ioo_mem_nhds (sep i j e) (lt_add_one _))).mono fun _ h _ => h
  obtain ⟨ε,hε,v⟩ := Metric.eventually_nhds_iff.mp s
  have big : ∀ᶠ n in atTop, ∀ i j, 2*(‖x i-x j‖+1) ≤ (exhaustion n).L :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => large_period _
  have u : ∀ᶠ n in atTop, ∀ y ∈ Metric.ball x ε, Jets B y (6+1)
      (fun a => sector (exhaustion n) V σ a Finset.univ) := by
    filter_upwards [large_period L,big] with n hn hb y hy
    refine h _ hn k y σ (fun i j e => ?_) _
    rw [lift_dist _ _ _ (by linarith [(v hy i j e).2,hb i j])]
    exact (v hy i j e).1
  exact (limit_smooth Metric.isOpen_ball (convex_ball _ _) b 6 u
    (fun y hy => values k y σ (fun i j e => (v hy i j e).1) Finset.univ)).contDiffAt
      (Metric.ball_mem_nhds x hε)

end Orient.Evo
