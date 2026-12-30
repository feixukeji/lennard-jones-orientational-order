import Orient.Statement
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! Reverse martingales in L². The intersection is the raw intersection:
we exhibit a common measurable version of the limit. -/
noncomputable section
open Filter MeasureTheory Topology Set
namespace Orient
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
variable {𝕜 : Type} [RCLike 𝕜]

def proj {b : MeasurableSpace Ω} (hb : b ≤ m) (f : Lp 𝕜 2 P) : Lp 𝕜 2 P :=
  condExpL2 𝕜 𝕜 hb f

lemma proj_inner {b : MeasurableSpace Ω} (hb : b ≤ m) (f g : Lp 𝕜 2 P)
    (hg : AEStronglyMeasurable[b] g P) :
    inner 𝕜 (proj (m := m) hb f) g = inner 𝕜 f g :=
  inner_condExpL2_eq_inner_fun hb f g hg

lemma proj_meas {b : MeasurableSpace Ω} (hb : b ≤ m) (f : Lp 𝕜 2 P) :
    AEStronglyMeasurable[b] (proj (m := m) hb f) P :=
  aestronglyMeasurable_condExpL2 hb f

lemma proj_sq {b c : MeasurableSpace Ω} {hb : b ≤ m} {hc : c ≤ m}
    (h : c ≤ b) (f : Lp 𝕜 2 P) :
    ‖proj (m := m) hb f - proj (m := m) hc f‖^2 =
    ‖proj (m := m) hb f‖^2 - ‖proj (m := m) hc f‖^2 := by
  rw [norm_sub_sq (𝕜 := 𝕜), proj_inner (m := m) hb _ _ ((proj_meas (m := m) hc _).mono h),
    ← proj_inner (m := m) hc f _ (proj_meas (m := m) hc _), inner_self_eq_norm_sq]
  ring

theorem reverseL2 {b : ℕ → MeasurableSpace Ω} (hb : ∀ i, b i ≤ m)
    (dec : Antitone b) (f : Lp 𝕜 2 P) :
    Tendsto (fun i => proj (hb i) f) atTop (𝓝 (proj (iInf_le_of_le 0 (hb 0) : iInf b ≤ m) f)) := by
  let u := fun i => proj (hb i) f
  have decr : Antitone fun i => ‖u i‖^2 := by
    intro i j ij
    apply sub_nonneg.mp
    rw [← proj_sq (hb := hb i) (hc := hb j) (dec ij) f]
    exact sq_nonneg _
  have cv := tendsto_atTop_ciInf decr ⟨0, by rintro _ ⟨i,rfl⟩; exact sq_nonneg _⟩
  have cau : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨i, hi⟩ := Metric.cauchySeq_iff'.mp cv.cauchySeq (ε^2) (by positivity)
    refine ⟨i, fun j hj => ?_⟩
    have h := hi j hj
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (decr hj)),
      ← proj_sq (hb := hb i) (hc := hb j) (dec hj) f] at h
    rw [dist_comm, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete cau
  have hvm : AEStronglyMeasurable[iInf b] v P := by
    obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
    have hm (n : ℕ) : AEStronglyMeasurable[b (φ n)] (u (φ n)) P := proj_meas _ _
    let w := fun n => (hm n).mk (u (φ n))
    let W := fun x => limUnder atTop (fun n => w n x)
    have mw (i : ℕ) : StronglyMeasurable[b i] W := by
      let g : ℕ → Ω → 𝕜 := fun n => w (max n i)
      have he : W = fun x => limUnder atTop (fun n => g n x) := by
        funext x
        unfold W limUnder
        congr 1
        apply Filter.map_congr
        filter_upwards [eventually_ge_atTop i] with n hn
        simp [g, max_eq_left hn]
      rw [he]
      let _ : MeasurableSpace Ω := b i
      exact StronglyMeasurable.limUnder fun n =>
        (hm (max n i)).stronglyMeasurable_mk.mono
          (dec ((le_max_right n i).trans (hφ.id_le _)))
    have hW : Measurable[iInf b] W := fun s hs =>
      MeasurableSpace.measurableSet_iInf.mpr fun i => (mw i).measurable hs
    refine hW.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [hlim, ae_all_iff.mpr (fun n => (hm n).ae_eq_mk)] with x hx hx'
    exact (show Tendsto (fun n => w n x) atTop (𝓝 (v x)) from
      hx.congr hx').limUnder_eq
  have ht : iInf b ≤ m := iInf_le_of_le 0 (hb 0)
  have eq (g : Lp 𝕜 2 P) (hg : AEStronglyMeasurable[iInf b] g P) :
      inner 𝕜 v g = inner 𝕜 (proj ht f) g := by
    rw [proj_inner ht _ _ hg]
    exact tendsto_nhds_unique (hv.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun i =>
        (proj_inner (hb i) f g (hg.mono (iInf_le b i))).symm)
  have he : v = proj ht f := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := 𝕜), inner_sub_left,
      eq _ (hvm.sub (proj_meas ht f) |>.congr (Lp.coeFn_sub _ _).symm), sub_self]
  rwa [← he]
end Orient
