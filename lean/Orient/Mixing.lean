import Orient.Condition
import Orient.Reverse

noncomputable section
open Filter Topology MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped ComplexConjugate
namespace Orient
variable {P : Measure Config} {m n β μ : ℝ}
variable {𝕜 : Type} [RCLike 𝕜]

def LocalObs {E : Type} (f : Config → E) : Prop :=
  ∃ R : ℝ, ∀ S T : Config, (∀ x : Plane, ‖x‖ ≤ R → (x ∈ S.val ↔ x ∈ T.val)) → f S = f T

lemma outside {E : Type} [MeasurableSpace E] {f : Config → E}
    (hm : Measurable f) (hl : LocalObs f) (i : ℕ) :
    ∀ᶠ y in far, Measurable[extField i] (tr f y) := by
  obtain ⟨R,hR⟩ := hl
  have t : Tendsto (fun z : Plane => ‖z‖) far atTop := tendsto_comap
  filter_upwards [t.eventually (eventually_gt_atTop (i + R))] with y hy
  have he : tr f y = (tr f y) ∘ (fun S : Config => S.out (Metric.closedBall 0 (i : ℝ))) := by
    funext S
    refine hR _ _ fun x hx => ?_
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      rw [mem_closedBall_zero_iff]
      change _ < ‖y‖ at hy
      change ‖z + -y‖ ≤ R at hx
      rw [← sub_eq_add_neg, norm_sub_rev] at hx
      linarith [norm_le_norm_sub_add y z]
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz.1,rfl⟩
  rw [he]
  exact (hm.comp (Config.measurable_shift' _)).comp (comap_measurable _)

lemma tr_lp (hs : Stationary P) {f : Config → 𝕜} (hf : MemLp f 2 P) (y : Plane) :
    MemLp (tr f y) 2 P :=
  hf.comp_measurePreserving (show MeasurePreserving (Config.shift (-y)) P P from
    ⟨Config.measurable_shift' _, hs.shift _⟩)

def vec (hs : Stationary P) {f : Config → 𝕜} (hf : MemLp f 2 P) (y : Plane) :=
  (tr_lp hs hf y).toLp (tr f y)

lemma vec_norm (hs : Stationary P) {f : Config → 𝕜} (hf : MemLp f 2 P) (y : Plane) :
    ‖vec hs hf y‖ = ‖hf.toLp f‖ := by
  rw [vec, Lp.norm_toLp, Lp.norm_toLp]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (show MeasurePreserving (Config.shift (-y)) P P from ⟨Config.measurable_shift' _, hs.shift _⟩))

lemma proj_tr (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P)
    (hs : Stationary P) {f : Config → 𝕜} (hf : MemLp f 2 P) (y : Plane) :
    proj tail_le (vec hs hf y) = proj tail_le (hf.toLp f) := by
  have := hP.prob
  apply Lp.ext
  exact ((tr_lp hs hf y).condExpL2_ae_eq_condExp (𝕜 := 𝕜) tail_le).trans
    ((tail_tr hn hm hb hP (hf.integrable one_le_two) y).trans
      (hf.condExpL2_ae_eq_condExp (𝕜 := 𝕜) tail_le).symm)

lemma inner_vec (hs : Stationary P) {f : Config → 𝕜} (hf : MemLp f 2 P) (y z : Plane) :
    inner 𝕜 (vec hs hf y) (vec hs hf z) = inner 𝕜 (hf.toLp f) (vec hs hf (z-y)) := by
  rw [L2.inner_def, L2.inner_def]
  conv_rhs => rw [← tr_integral hs _ y]
  have sh : MeasurePreserving (Config.shift (-y)) P P := ⟨Config.measurable_shift' _, hs.shift _⟩
  apply integral_congr_ae
  filter_upwards [(tr_lp hs hf y).coeFn_toLp, (tr_lp hs hf z).coeFn_toLp,
    sh.quasiMeasurePreserving.ae hf.coeFn_toLp,
    sh.quasiMeasurePreserving.ae (tr_lp hs hf (z-y)).coeFn_toLp] with S hy hz hf' ht
  simp only [vec, tr, hy, hz, hf', ht, Config.shift_shift, show -y + -(z-y) = -z by abel]

lemma mixing (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P)
    (hs : Stationary P) [MeasurableSpace 𝕜] [BorelSpace 𝕜] {f : Config → 𝕜}
    (hf : MemLp f 2 P) (me : Measurable f) (hl : LocalObs f) :
    let v := hf.toLp f
    let w := proj tail_le v
    Tendsto (fun y => inner 𝕜 v (vec hs hf y)) far (𝓝 (inner 𝕜 w w)) := by
  intro v w
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have t := (reverseL2 ext_le ext_anti v).sub_const w
  have tt : Tendsto (fun i => ‖proj (ext_le i) v - w‖ * ‖v‖) atTop (𝓝 0) := by
    simpa [w, tail] using t.norm.mul_const ‖v‖
  obtain ⟨i,hi⟩ := (tt.eventually (gt_mem_nhds hε)).exists
  filter_upwards [outside me hl i] with y hy
  have my : AEStronglyMeasurable[extField i] (vec hs hf y) P :=
    hy.stronglyMeasurable.aestronglyMeasurable.congr (tr_lp hs hf y).coeFn_toLp.symm
  have he : inner 𝕜 w w = inner 𝕜 w (vec hs hf y) := by
    conv_lhs => rhs; rw [show w = proj tail_le (vec hs hf y) from (proj_tr hn hm hb hP hs hf y).symm]
    rw [← inner_conj_symm, proj_inner _ _ _ (proj_meas tail_le v), inner_conj_symm]
  rw [dist_eq_norm, he, ← proj_inner (ext_le i) v _ my, ← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans_lt (by rw [vec_norm]; exact hi)

lemma corr_limit (hn : 2 < n) (hm : n < m) (hb : 0 < β) (hP : Exp.IsGibbs m n β μ P)
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {f : Config → 𝕜}
    (hf : MemLp f 2 P) (me : Measurable f) (hl : LocalObs f) :
    Tendsto (fun y => ∫ S, conj (f S) * tr f y S ∂P) far
      (𝓝 ((↑(∫ S, ‖P[f | tail] S‖^2 ∂P)) : 𝕜)) := by
  have := hP.prob
  have hs := gibbsStationary _ _ _ _ hn hm hb _ hP
  have h := mixing hn hm hb hP hs hf me hl
  let w := proj tail_le (hf.toLp f)
  have he : inner 𝕜 w w = ((↑(∫ S, ‖P[f | tail] S‖^2 ∂P)) : 𝕜) := by
    rw [L2.inner_def, ← integral_ofReal]
    apply integral_congr_ae
    filter_upwards [show w =ᵐ[P] P[f | tail] from
      hf.condExpL2_ae_eq_condExp (𝕜 := 𝕜) tail_le] with S hS
    rw [hS, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [← he]
  refine h.congr fun y => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (tr_lp hs hf y).coeFn_toLp] with S h1 h2
  rw [h1, vec, h2, RCLike.inner_apply, mul_comm]

end Orient
