import Orient.Couple.Plans

/-! Simultaneous linear constraints on a compact set of plans. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Orient.Couple
variable {d e : ℕ} {P : Measure (Vec d)} {Q : Measure (Vec e)}
  {J L : Measure (Vec d × Vec e)}

def blend (t : ℝ) (J L : Measure (Vec d × Vec e)) :=
  ENNReal.ofReal (1-t) • J + ENNReal.ofReal t • L

lemma coupled_blend {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hj : Coupled P Q J) (hl : Coupled P Q L) : Coupled P Q (blend t J L) := by
  have he : ENNReal.ofReal (1-t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  unfold blend Coupled
  rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_snd]
  simp only [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable, hj.1, hj.2, hl.1, hl.2, ← add_smul, he,
    one_smul, and_self]

lemma integral_blend {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {f : Vec d × Vec e → ℝ} (hj : Integrable f J) (hl : Integrable f L) :
    (∫ z, f z ∂blend t J L) = (1-t) * (∫ z, f z ∂J) + t * (∫ z, f z ∂L) := by
  rw [blend, integral_add_measure (hj.smul_measure ENNReal.ofReal_ne_top)
    (hl.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  rfl

variable {ι : Type}

private theorem project (s : Finset ι) (a b : ι → ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, ((1-t)*a i + t*b i)^2) :
    ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, a i * b i := by
  let F (t : ℝ) := ∑ i ∈ s, (2 * (a i * b i - a i ^ 2) + t * (b i - a i)^2)
  have hc : Continuous F := by unfold F; fun_prop
  have hp : 0 ≤ F 0 := by
    apply ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < t from ht)
    have he : t * F t =
        (∑ i ∈ s, ((1-t)*a i + t*b i)^2) - ∑ i ∈ s, a i ^ 2 := by
      unfold F
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    exact sub_nonneg.mpr (h _ ⟨le_of_lt ht, le_of_lt ht'⟩)
  simp only [F, zero_mul, add_zero, ← Finset.mul_sum, Finset.sum_sub_distrib] at hp
  linarith

theorem simultaneous [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ι → Vec d × Vec e → ℝ) (hf : ∀ i, Controlled P Q (f i))
    (h : ∀ (s : Finset ι) (w : ι → ℝ), ∃ J, Coupled P Q J ∧
      ∑ i ∈ s, w i * (∫ z, f i z ∂J) ≤ 0) :
    ∃ J, Coupled P Q J ∧ ∀ i, (∫ z, f i z ∂J) = 0 := by
  classical
  let X := ProbabilityMeasure (Vec d × Vec e)
  let F (i : ι) (J : X) := ∫ z, f i z ∂(J : Measure _)
  let T (i : ι) := plans P Q ∩ F i ⁻¹' {0}
  have hS := plans_compact P Q
  have hc (i : ι) : ContinuousOn (F i) (plans P Q) := (hf i).continuous
  have ht (i : ι) : IsClosed (T i) :=
    hS.isClosed.isClosed_eq (hc i) continuousOn_const
  suffices hs : ∀ s : Finset ι, (plans P Q ∩ ⋂ i ∈ s, T i).Nonempty by
    obtain ⟨J,hj,hj'⟩ := hS.inter_iInter_nonempty T ht hs
    exact ⟨J, hj, fun i => (mem_iInter.mp hj' i).2⟩
  intro s
  have hsum : ContinuousOn (fun J => ∑ i ∈ s, (F i J)^2) (plans P Q) :=
    continuousOn_finsetSum _ fun i _ => (hc i).pow 2
  obtain ⟨J,hj,hm⟩ := hS.exists_isMinOn (plans_nonempty P Q) hsum
  obtain ⟨L,hl,hw⟩ := h s (fun i => F i J)
  have hl' := project s (fun i => F i J) (fun i => ∫ z, f i z ∂L) (by
    intro t htime
    have hJ : Coupled P Q (J : Measure (Vec d × Vec e)) := hj
    have hmix := coupled_blend htime hJ hl
    apply le_trans (hm (a := ⟨_,prob_of_coupled hmix⟩) hmix)
    exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
      (integral_blend htime ((hf i).integrable hJ) ((hf i).integrable hl))))
  refine ⟨J,hj,mem_iInter₂.mpr fun i hi => ⟨hj, ?_⟩⟩
  change F i J = 0
  exact sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (f := fun i => F i J ^ 2) (fun i _ => sq_nonneg _) hi).trans
      (hl'.trans hw)) (sq_nonneg _))

end Orient.Couple
