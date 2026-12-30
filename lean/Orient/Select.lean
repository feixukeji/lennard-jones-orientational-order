import Orient.Observable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter LJ LJ.Local LJ.Exp
namespace Orient

variable {P : Measure Config} {m n β μ ℓ q ρ K : ℝ}

lemma density_tail (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : Exp.IsGibbs m n β μ P)
    (hd : ∀ Q, Exp.IsGibbs m n β μ Q → ρ ≤ ∫ S, N 0 S ∂Q) :
    ∀ᵐ S ∂P, ρ ≤ P[N 0 | tail] S := by
  have := hP.prob
  let A := {S | ¬ ρ ≤ P[N 0 | tail] S}
  have ha : MeasurableSet[tail] A := by
    have md : Measurable[tail] (P[N 0 | tail]) := stronglyMeasurable_condExp.measurable
    let _ : MeasurableSpace Config := tail
    exact (measurableSet_le (measurable_const (a := ρ)) md).compl
  rw [ae_iff]
  change P A = 0
  by_contra hp
  let Q := ProbabilityTheory.cond P A
  have hQ := tail_gibbs hP ha hp
  have : IsProbabilityMeasure Q := hQ.prob
  have hlt : ∀ᵐ S ∂Q, Q[N 0 | tail] S < ρ := by
    filter_upwards [ae_cond_mem (μ := P) (tail_le A ha),
      tail_condExp ha hp ((N_lp hn hm hb hP).integrable one_le_two)] with S hS he
    exact he.trans_lt (not_le.mp hS)
  have hi := (integrable_const (μ := Q) ρ).sub
    (show Integrable (Q[N 0 | tail]) Q from integrable_condExp)
  have hle : ∫ S, ρ - Q[N 0 | tail] S ∂Q ≤ 0 := by
    rw [integral_sub (integrable_const _) integrable_condExp,integral_const,
      probReal_univ,one_smul,integral_condExp tail_le]
    exact sub_nonpos.mpr (hd Q hQ)
  have hnn : 0 ≤ᵐ[Q] fun S => ρ - Q[N 0 | tail] S := hlt.mono fun _ h => sub_nonneg.mpr h.le
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
    (le_antisymm hle (integral_nonneg_of_ae hnn))
  obtain ⟨S,h₁,h₂⟩ := (hlt.and he).exists
  exact (sub_pos.mpr h₁).ne' h₂

lemma mark_tail (hn : 2 < n) (hm : n < m) (hb : 0 < β)
    (hP : Exp.IsGibbs m n β μ P) (ℓ q : ℝ) :
    ∀ᵐ S ∂P, ‖P[h ℓ q 0 | tail] S‖ ≤ P[N 0 | tail] S := by
  have := hP.prob
  have hi := ((h_lp hn hm hb hP ℓ q).integrable one_le_two).norm
  have hj := (N_lp hn hm hb hP).integrable one_le_two
  exact (norm_condExp_le (μ := P) (m := tail) (h ℓ q 0)).trans
    (condExp_mono hi hj (Eventually.of_forall (norm_h _ _)))

/-- Localize the complex tail mean in a small ball. This avoids choosing an
argument across a branch cut. -/
lemma select_ball [IsProbabilityMeasure P] {D : Config → ℝ} {H : Config → ℂ}
    (md : Measurable[tail] D) (mh : Measurable[tail] H)
    (id : Integrable D P) (ih : Integrable H P)
    {δ : ℝ} (hδ : 0 < δ) (hcost : (∫ S, D S ∂P) - (∫ S, ‖H S‖ ∂P) ≤ δ) :
    ∃ (A : Set Config) (z : ℂ), MeasurableSet[tail] A ∧ P A ≠ 0 ∧
      ∀ S ∈ A, D S - ‖H S‖ ≤ 2*δ ∧ ‖H S - z‖ ≤ δ := by
  let B := {S | D S - ‖H S‖ ≤ 2*δ}
  have mb : MeasurableSet[tail] B := by
    let _ : MeasurableSpace Config := tail
    exact measurableSet_le (md.sub mh.norm) measurable_const
  have hp : P B ≠ 0 := by
    intro hB
    have hle : (fun _ => 2*δ) ≤ᵐ[P] (fun S => D S - ‖H S‖) := by
      filter_upwards [show ∀ᵐ S ∂P, S ∉ B by simpa [ae_iff] using hB] with S hS
      exact le_of_not_ge hS
    have h := integral_mono_ae (integrable_const _) (id.sub ih.norm) hle
    simp only [Pi.sub_apply] at h
    rw [integral_sub id ih.norm, integral_const,probReal_univ,one_smul] at h
    linarith
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq ℂ
  let A := fun i => B ∩ {S | ‖H S - v i‖ ≤ δ}
  have hc : B ⊆ ⋃ i, A i := by
    intro S hS
    obtain ⟨i,hi⟩ := hv.exists_dist_lt (H S) hδ
    rw [dist_eq_norm] at hi
    exact mem_iUnion.mpr ⟨i,hS,hi.le⟩
  obtain ⟨i,hi⟩ : ∃ i, P (A i) ≠ 0 := by
    by_contra! h
    exact hp (measure_mono_null hc (measure_iUnion_null h))
  refine ⟨A i,v i,?_,hi,fun _ h => h⟩
  let _ : MeasurableSpace Config := tail
  exact mb.inter (measurableSet_le (mh.sub_const _).norm measurable_const)

lemma one_point [IsProbabilityMeasure P] {D : Config → ℝ} {H : Config → ℂ}
    (id : Integrable D P) (ih : Integrable H P) {δ : ℝ} {z : ℂ}
    (h : ∀ᵐ S ∂P, D S - ‖H S‖ ≤ 2*δ ∧ ‖H S - z‖ ≤ δ) :
    (∫ S, D S ∂P) - 4*δ ≤ ‖∫ S, H S ∂P‖ := by
  have a : ∀ᵐ S ∂P, D S ≤ ‖z‖ + 3*δ := by
    filter_upwards [h] with S hS
    linarith [hS.1,hS.2,norm_le_norm_sub_add (H S) z]
  have b := integral_mono_ae id (integrable_const _) a
  rw [integral_const,probReal_univ,one_smul] at b
  have c := norm_integral_le_of_norm_le (f := fun S => H S - z)
    (integrable_const (μ := P) δ) (h.mono fun _ hs => hs.2)
  rw [integral_sub ih (integrable_const _),integral_const,integral_const,probReal_univ,
    one_smul,one_smul,norm_sub_rev] at c
  linarith [norm_le_norm_sub_add z (∫ S, H S ∂P)]
end Orient
