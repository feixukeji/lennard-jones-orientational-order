import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-!
A Hilbert-space proof of the ordinary correlation limit. Use
exterior-measurable subspaces decreasing with the observation radius.
A family of translated observables only needs local L² approximants
at infinity. We also derive the uniform bound from the tail mean and
a criterion for recovering an unaveraged conditional identity.
-/

namespace SunHu.Tail
noncomputable section

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : ℕ → Submodule ℂ E} [∀ n, (A n).HasOrthogonalProjection]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem projection_diff (anti : Antitone A) {i j : ℕ} (le : i ≤ j) (f : E) :
    dist ((A i).starProjection f) ((A j).starProjection f) ^ 2 =
    ‖(A i).starProjection f‖ ^ 2 - ‖(A j).starProjection f‖ ^ 2 := by
  have e1 := Submodule.starProjection_inner_eq_zero (K:=A i) f _
    (anti le ((A j).starProjection_apply_mem f))
  have e2 := Submodule.starProjection_inner_eq_zero (K:=A j) f _
    ((A j).starProjection_apply_mem f)
  have orth : ⟪(A i).starProjection f - (A j).starProjection f,
        (A j).starProjection f⟫ = 0 := by
    rw [inner_sub_left] at e1 e2 ⊢
    exact sub_eq_zero.mpr ((sub_eq_zero.mp e1).symm.trans (sub_eq_zero.mp e2))
  have eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [sub_add_cancel] at eq
  rw [dist_eq_norm]
  linarith only [eq]

theorem cauchy_projection (anti : Antitone A) (f : E) :
    CauchySeq (fun n => (A n).starProjection f) := by
  let g (n : ℕ) := ‖(A n).starProjection f‖ ^ 2
  have dec : Antitone g := by
    intro i j le
    unfold g
    exact sub_nonneg.mp ((projection_diff anti le f) ▸ sq_nonneg _)
  have bd : BddBelow (Set.range g) :=
    ⟨0, by rintro _ ⟨i,rfl⟩; exact sq_nonneg _⟩
  have conv := tendsto_atTop_ciInf dec bd
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp conv (ε^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  rw [dist_comm,projection_diff anti hn f]
  have h := hN N le_rfl
  rw [Real.dist_eq] at h
  exact lt_of_le_of_lt (sub_le_sub_left (ciInf_le bd n) (g N)) (lt_of_le_of_lt (le_abs_self _) h)

theorem projection_closed (T : Submodule ℂ E) [T.HasOrthogonalProjection] :
    IsClosed (T : Set E) := by
  have h : (T : Set E) = {x | T.starProjection x = x} := by
    ext x
    exact Submodule.starProjection_eq_self_iff.symm
  rw [h]
  exact isClosed_eq T.starProjection.continuous continuous_id

variable [CompleteSpace E] {T : Submodule ℂ E} [T.HasOrthogonalProjection]

theorem projection_limit (anti : Antitone A) (hT : T = ⨅ n, A n) (f : E) :
    Tendsto (fun n => (A n).starProjection f) atTop (𝓝 (T.starProjection f)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchy_projection anti f)
  have mem : x ∈ T := by
    rw [hT, Submodule.mem_iInf]
    intro i
    apply (projection_closed (A i)).mem_of_tendsto hx
    exact eventually_atTop.mpr ⟨i,fun j le => anti le ((A j).starProjection_apply_mem f)⟩
  have orth (y) (hy : y ∈ T) : ⟪f-x, y⟫ = 0 := by
    rw [hT,Submodule.mem_iInf] at hy
    have h := ((tendsto_const_nhds (x:=f)).sub hx).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=y))
    exact tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
      (Eventually.of_forall fun j => Submodule.starProjection_inner_eq_zero f y (hy j))
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u:=f) mem orth]
  exact hx


omit [CompleteSpace E] in
theorem split_norm (K : Submodule ℂ E) [K.HasOrthogonalProjection] (f : E) :
    ‖f - K.starProjection f‖ ^ 2 = ‖f‖ ^ 2 - ‖K.starProjection f‖ ^ 2 := by
  have eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (Submodule.starProjection_inner_eq_zero (K:=K) f _ (K.starProjection_apply_mem f))
  rw [sub_add_cancel] at eq
  linarith only [eq]

omit [CompleteSpace E] in
theorem residual (K : Submodule ℂ E) [K.HasOrthogonalProjection] {f : E} (hf : ‖f‖ ≤ 1) :
    ‖f - K.starProjection f‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [split_norm]
  exact le_trans (sub_le_self _ (sq_nonneg _)) ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hf)

omit [CompleteSpace E] in
theorem fixed_inner {f g : E} (hg : T.starProjection g = T.starProjection f) :
    ⟪g,T.starProjection f⟫ = (↑‖T.starProjection f‖:ℂ)^2 := by
  have h := Submodule.starProjection_inner_eq_zero (K:=T) g _ (T.starProjection_apply_mem f)
  rw [hg,inner_sub_left] at h
  exact (sub_eq_zero.mp h).trans (inner_self_eq_norm_sq_to_K _)

omit [CompleteSpace E] in
/-- Uniform in the observation locations, including coincident
ones. There is no limit operation in this inequality. -/
theorem covariance_bound {f g : E} (norms : ‖g‖=‖f‖)
    (hg : T.starProjection g = T.starProjection f) :
    ‖⟪g,f⟫ - (↑‖T.starProjection f‖:ℂ)^2‖ ≤ ‖f‖^2 - ‖T.starProjection f‖^2 := by
  have orth := inner_eq_zero_symm.mp
    (Submodule.starProjection_inner_eq_zero (K:=T) f _ (T.starProjection_apply_mem g))
  have eq : ⟪g,f⟫ - (↑‖T.starProjection f‖:ℂ)^2 =
      ⟪g-T.starProjection g,f-T.starProjection f⟫ := by
    rw [inner_sub_left,orth,sub_zero,inner_sub_right,fixed_inner hg]
  have same : ‖g-T.starProjection g‖ = ‖f-T.starProjection f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [split_norm,split_norm,norms,hg]
  rw [eq]
  apply le_trans (norm_inner_le_norm _ _)
  rw [same,←sq,split_norm]

/-- b is an arbitrary filter, for example the cocompact filter
of displacements on the plane. -/
theorem correlation_limit {Y : Type*} (b : Filter Y) (f : E) (g : Y → E)
    (anti : Antitone A) (hT : T = ⨅ n, A n)
    (hf : ‖f‖ ≤ 1) (gn : ∀ y, ‖g y‖ ≤ 1)
    (fixed : ∀ y, T.starProjection (g y) = T.starProjection f)
    (approx : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in b, ∃ z ∈ A n, ‖g y-z‖ < ε) :
    Tendsto (fun y => ⟪g y,f⟫) b (𝓝 ((↑‖T.starProjection f‖:ℂ)^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep : 0 < ε / 2 := half_pos he
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp (projection_limit anti hT f) (ε/2) ep
  have hd := hn n le_rfl
  rw [dist_eq_norm] at hd
  filter_upwards [approx n (ε/2) ep] with y hy
  obtain ⟨z,hz,hzy⟩ := hy
  have orth : ⟪z, f - (A n).starProjection f⟫ = 0 :=
    inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero f z hz)
  have eq : ⟪g y,f⟫ - (↑‖T.starProjection f‖:ℂ)^2 =
      ⟪g y-z,f-(A n).starProjection f⟫ +
      ⟪g y,(A n).starProjection f-T.starProjection f⟫ := by
    rw [inner_sub_left,orth,sub_zero,inner_sub_right,inner_sub_right,fixed_inner (fixed y)]
    ring
  rw [dist_eq_norm,eq]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have t1 := (norm_inner_le_norm (𝕜:=ℂ) (g y-z) (f-(A n).starProjection f)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (residual _ hf))
  have t2 := (norm_inner_le_norm (𝕜:=ℂ) (g y)
    ((A n).starProjection f-T.starProjection f)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (gn y))
  linarith only [t1,t2,hzy,hd]

end Hilbert

section Tail

variable {Ω : Type*} {sub : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {m : ℕ → MeasurableSpace Ω}

omit m₀ in
theorem decreasing_limsup {g : ℕ → Ω → ℝ} (hm : Antitone m)
    (hg : ∀ i, Measurable[m i] (g i)) :
    Measurable[⨅ n, m n] (fun x => limsup (fun j => g j x) atTop) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  let f (j : ℕ) := if i ≤ j then g j else fun _ => (0:ℝ)
  have aux (j) : Measurable[m i] (f j) := by
    unfold f
    split
    · exact (hg j).mono (hm ‹_›) le_rfl
    · exact measurable_const
  have eq : (fun x => limsup (fun j => g j x) atTop) =
      (fun x => limsup (fun j => f j x) atTop) := by
    funext x
    apply limsup_congr
    filter_upwards [eventually_ge_atTop i] with j hj
    simp [f,hj]
  rw [eq]
  exact Measurable.limsup aux hs

/-- The completed intersection is exactly the completed tail.
Choose versions at each radius, then use a single limsup version
for each real component. -/
theorem intersection_eq (μ : Measure Ω) (hm : Antitone m) :
    lpMeas ℂ ℂ (⨅ n, m n) 2 μ = ⨅ n, lpMeas ℂ ℂ (m n) 2 μ := by
  apply le_antisymm
  · apply le_iInf
    intro i f hf
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono (iInf_le m i))
  intro f hf
  rw [Submodule.mem_iInf] at hf
  have h (n) := mem_lpMeas_iff_aestronglyMeasurable.mp (hf n)
  let g (n) := (h n).mk f
  have hg (n) : Measurable[m n] (g n) := (h n).stronglyMeasurable_mk.measurable
  have ae : ∀ᵐ x ∂μ, ∀ n, f x = g n x :=
    ae_all_iff.mpr fun n => (h n).ae_eq_mk
  let R x := limsup (fun n => (g n x).re) atTop
  let J x := limsup (fun n => (g n x).im) atTop
  have hr : Measurable[⨅ n, m n] R :=
    decreasing_limsup (g:=fun n x => (g n x).re) hm (fun n => Complex.measurable_re.comp (hg n))
  have hj : Measurable[⨅ n, m n] J :=
    decreasing_limsup (g:=fun n x => (g n x).im) hm (fun n => Complex.measurable_im.comp (hg n))
  have both : Measurable[⨅ n, m n] (fun x => (R x : ℂ) + (J x : ℂ)*Complex.I) :=
    hr.complex_ofReal.add (hj.complex_ofReal.mul measurable_const)
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine ⟨_,both.stronglyMeasurable,?_⟩
  filter_upwards [ae] with x hx
  simp only [R,J,←hx,limsup_const,Complex.re_add_im]

theorem decreasing_L2 (μ : Measure Ω) (hm : Antitone m) :
    Antitone (fun n => lpMeas ℂ ℂ (m n) 2 μ) := by
  intro i j hij f hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono (hm hij))

variable [IsFiniteMeasure μ]

theorem projection_conditional (hs : sub ≤ m₀) (f : Lp ℂ 2 μ) :
    ((condExpL2 ℂ ℂ hs f : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ] μ[(f : Ω → ℂ) | sub] := by
  exact ae_eq_condExp_of_forall_setIntegral_eq hs
    ((Lp.memLp f).integrable (by norm_num))
    (fun _ _ _ => (integrable_condExpL2_of_isFiniteMeasure hs).integrableOn)
    (fun s hs' hl => integral_condExpL2_eq hs f hs' hl.ne)
    (aestronglyMeasurable_condExpL2 _ _)


omit [IsFiniteMeasure μ] in
theorem norm_sq_integral (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜:=ℂ) f f)]
  simp only [inner_self_eq_norm_sq]

theorem tail_mass (hs : sub ≤ m₀) (f : Lp ℂ 2 μ) :
    ‖(condExpL2 ℂ ℂ hs f : Lp ℂ 2 μ)‖ ^ 2 =
    ∫ x, ‖μ[(f : Ω → ℂ) | sub] x‖ ^ 2 ∂μ := by
  rw [norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [projection_conditional hs f] with x hx
  simp only [hx]

theorem same_projection (hs : sub ≤ m₀) {f g : Lp ℂ 2 μ}
    (h : ∀ s : Set Ω, MeasurableSet[sub] s → ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ) :
    (condExpL2 ℂ ℂ hs g : Lp ℂ 2 μ) = (condExpL2 ℂ ℂ hs f : Lp ℂ 2 μ) := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (projection_conditional hs f).symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hs ((Lp.memLp f).integrable (by norm_num))
  · exact fun _ _ _ => (integrable_condExpL2_of_isFiniteMeasure hs).integrableOn
  · exact fun s hmeas hl => (integral_condExpL2_eq hs g hmeas hl.ne).trans (h s hmeas)
  · exact aestronglyMeasurable_condExpL2 _ _

omit [IsFiniteMeasure μ] in
/-- The exterior conditional expectations converge in L² for any
decreasing family of sigma fields. The intersection is literal. -/
theorem reverse_L2 (anti : Antitone m) (subord : ∀ n, m n ≤ m₀) (f : Lp ℂ 2 μ) :
    Tendsto (fun n => (condExpL2 ℂ ℂ (subord n) f : Lp ℂ 2 μ)) atTop
      (𝓝 (condExpL2 ℂ ℂ (iInf_le_of_le 0 (subord 0)) f : Lp ℂ 2 μ)) := by
  let : ∀ n, (lpMeas ℂ ℂ (m n) 2 μ).HasOrthogonalProjection :=
    fun n => by
      let : Fact (m n ≤ m₀) := ⟨subord n⟩
      infer_instance
  let : Fact ((⨅ n, m n) ≤ m₀) := ⟨iInf_le_of_le 0 (subord 0)⟩
  exact projection_limit (decreasing_L2 μ anti) (intersection_eq μ anti) f


def pair (f g : Lp ℂ 2 μ) : ℂ := ∫ x, f x * (starRingEnd ℂ) (g x) ∂μ
def limiting (m : MeasurableSpace Ω) (f : Lp ℂ 2 μ) : ℝ :=
  ∫ x, ‖μ[(f : Ω → ℂ) | m] x‖ ^ 2 ∂μ

omit [IsFiniteMeasure μ] in
theorem pair_inner (f g : Lp ℂ 2 μ) : pair f g = inner ℂ g f := by
  simp only [pair,L2.inner_def,RCLike.inner_apply]

/-- For angular observables at 0 and at y, stationarity under
conditioning on every positive-probability tail event gives the
equal integrals 'fixed'. Truncating the six-neighbor search supplies
'approx'. Both conditions allow unbounded random search distances. -/
theorem angular {Y : Type*} (b : Filter Y) (f : Lp ℂ 2 μ) (g : Y → Lp ℂ 2 μ)
    (anti : Antitone m) (subord : ∀ n, m n ≤ m₀)
    (hf : ‖f‖ ≤ 1) (gn : ∀ y, ‖g y‖ = ‖f‖)
    (fixed : ∀ y (s : Set Ω), MeasurableSet[⨅ n, m n] s →
      ∫ x in s, g y x ∂μ = ∫ x in s, f x ∂μ)
    (approx : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in b,
      ∃ z : Lp ℂ 2 μ, AEStronglyMeasurable[m n] (z : Ω → ℂ) μ ∧ ‖g y-z‖ < ε) :
    Tendsto (fun y => pair f (g y)) b (𝓝 (↑(limiting (⨅ n, m n) f) : ℂ)) ∧
    ∀ y, 1-‖f‖^2 ≤ 1-(pair f (g y)).re ∧
      1-(pair f (g y)).re ≤ 2*(1-limiting (⨅ n, m n) f) := by
  let T := lpMeas ℂ ℂ (⨅ n, m n) 2 μ
  let A (n : ℕ) := lpMeas ℂ ℂ (m n) 2 μ
  let : ∀ n, (A n).HasOrthogonalProjection :=
    fun n => by
      let : Fact (m n ≤ m₀) := ⟨subord n⟩
      unfold A
      infer_instance
  have hs : (⨅ n, m n) ≤ m₀ := iInf_le_of_le 0 (subord 0)
  let : Fact ((⨅ n, m n) ≤ m₀) := ⟨hs⟩
  let : T.HasOrthogonalProjection := by unfold T; infer_instance
  have same : ∀ y, T.starProjection (g y) = T.starProjection f :=
    fun y => same_projection hs (fixed y)
  have eq : limiting (⨅ n, m n) f = ‖T.starProjection f‖ ^ 2 := (tail_mass hs f).symm
  rw [eq]
  constructor
  · simp only [pair_inner,Complex.ofReal_pow]
    refine correlation_limit (A:=A) b f g (decreasing_L2 μ anti) (intersection_eq μ anti)
      hf (fun y => (gn y).le.trans hf) same ?_
    intro n ε he
    filter_upwards [approx n ε he] with y h
    obtain ⟨z,hz,hd⟩ := h
    exact ⟨z,mem_lpMeas_iff_aestronglyMeasurable.mpr hz,hd⟩
  intro y
  rw [pair_inner]
  have bd := covariance_bound (gn y) (same y)
  have hr := (Complex.abs_re_le_norm _).trans bd
  rw [Complex.sub_re,←Complex.ofReal_pow,Complex.ofReal_re,abs_le] at hr
  have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hf
  constructor <;> linarith [hr.1,hr.2]

end Tail
end
end SunHu.Tail

