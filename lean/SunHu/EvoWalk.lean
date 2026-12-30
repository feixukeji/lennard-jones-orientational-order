import SunHu.EvoFlow

/-! Exact finite-step chain of a uniformization. Keep the initial
state, the current state and the count of genuine jumps, including
a jump that proposes the same state. Virtual steps are not counted. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace SunHu.Evo

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem bind_integral (K : Kernel X Y) (μ : Measure X) {f : Y → ℝ}
    (h : Integrable f (μ.bind K)) :
    ∫ y, f y ∂μ.bind K = ∫ x, ∫ y, f y ∂K x ∂μ := by
  have e : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) := by
    rw [Kernel.comp_apply,Kernel.const_apply]; exact h
  simpa only [Kernel.comp_apply,Kernel.const_apply] using Kernel.integral_comp e

abbrev Aug (X : Type*) := X × X × ℕ
def start (x : X) : Aug X := (x,x,0)
def record (a : Aug X) (y : X) : Aug X := (a.1,y,a.2.2+1)
def last (a : Aug X) := a.2.1
def jumps (a : Aug X) : ℝ := a.2.2

theorem m_start : Measurable (start (X:=X)) :=
  measurable_id.prodMk (measurable_id.prodMk measurable_const)
theorem m_record (a : Aug X) : Measurable (record a) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)
theorem m_last : Measurable (last (X:=X)) := measurable_fst.comp measurable_snd
theorem m_jumps : Measurable (jumps (X:=X)) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_snd.comp measurable_snd)

namespace Rate
variable (K : Rate X) (μ : Measure X)

def tag : Kernel (Aug X) (Aug X) :=
  ⟨fun a => ENNReal.ofReal K.L⁻¹ • (K.k (last a)).map (record a) +
      ENNReal.ofReal (K.remain (last a)) • Measure.dirac a,by
    apply Measure.measurable_of_measurable_coe
    intro B b
    have h (a : Aug X) : ((K.k (last a)).map (record a)) B =
        ∫⁻ y, B.indicator (1 : Aug X → ℝ≥0∞) (record a y) ∂K.k (last a) := by
      rw [← lintegral_indicator_one b,lintegral_map (measurable_one.indicator b) (m_record a)]
    let G : Kernel (Aug X) X := ⟨fun a => K.k (last a),K.k.measurable.comp m_last⟩
    have : IsFiniteKernel G := ⟨_,ENNReal.ofReal_lt_top,fun a => K.bound _⟩
    have m : Measurable (Function.uncurry (record (X:=X))) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk
        (((measurable_snd.comp measurable_snd).comp measurable_fst).add_const 1))
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,h]
    exact (measurable_const.mul (((measurable_one.indicator b).comp m).lintegral_kernel_prod_right' (κ:=G))).add
      ((K.remain_test.measurable.comp m_last).ennreal_ofReal.mul
        ((Measure.measurable_coe b).comp Measure.measurable_dirac))⟩

theorem tag_apply (a : Aug X) : K.tag a =
    ENNReal.ofReal K.L⁻¹ • (K.k (last a)).map (record a) +
    ENNReal.ofReal (K.remain (last a)) • Measure.dirac a := rfl

instance tag_markov : IsMarkovKernel K.tag := by
  refine ⟨fun a => ⟨?_⟩⟩
  have m : K.pad K (last a) univ = 1 := measure_univ
  rw [pad_apply] at m
  rw [tag_apply]
  simp only [Measure.add_apply,Measure.smul_apply,Measure.map_apply (m_record a)
    MeasurableSet.univ,preimage_univ,Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_of_mem (mem_univ _),Pi.one_apply] at m ⊢
  exact m

def walk : ℕ → Measure (Aug X)
  | 0 => μ.map start
  | n+1 => (walk n).bind K.tag

instance walk_prob [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (K.walk μ n) := by
  induction n with
  | zero =>
    refine ⟨?_⟩
    rw [walk,Measure.map_apply m_start MeasurableSet.univ,preimage_univ,measure_univ]
  | succ n ih =>
    refine ⟨?_⟩
    rw [walk,Measure.bind_apply MeasurableSet.univ K.tag.measurable.aemeasurable]
    simp

/-- Reachability induction, including per-jump additive costs. -/
theorem invariant {P : ℕ → Aug X → Prop} (m : ∀ n, MeasurableSet {a | P n a})
    (init : ∀ᵐ x ∂μ, P 0 (start x))
    (hold : ∀ n a, P n a → P (n+1) a)
    (jump : ∀ n a, P n a → ∀ᵐ y ∂K.k (last a), P (n+1) (record a y))
    (n : ℕ) : ∀ᵐ a ∂K.walk μ n, P n a := by
  induction n with
  | zero => rw [walk]; exact (ae_map_iff m_start.aemeasurable (m _)).mpr init
  | succ n ih =>
    have hm : MeasurableSet {a | ¬P (n+1) a} := (m (n+1)).compl
    rw [ae_iff,walk,Measure.bind_apply hm K.tag.measurable.aemeasurable]
    apply (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (lintegral_zero)
    filter_upwards [ih] with a h
    rw [tag_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      Measure.dirac_apply' _ hm,indicator_of_notMem
        (show a ∉ {z | ¬ P (n+1) z} from not_not.mpr (hold n a h))]
    have e := (ae_map_iff (m_record a).aemeasurable (m _)).mpr (jump n a h)
    rw [ae_iff] at e
    simp only [smul_eq_mul,e,mul_zero,add_zero]

theorem jumps_le (n : ℕ) : ∀ᵐ a ∂K.walk μ n, jumps a ≤ n := by
  apply K.invariant μ (P:=fun n a => jumps a ≤ n)
    (fun _ => measurableSet_le m_jumps measurable_const)
  · exact ae_of_all _ fun _ => le_rfl
  · intro n a h; exact h.trans (by simp)
  · intro n a h
    apply ae_of_all
    intro y
    simp only [jumps,record,Nat.cast_add,Nat.cast_one] at *
    linarith

theorem jumps_int [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable jumps (K.walk μ n) := by
  apply (integrable_const (n:ℝ)).mono' m_jumps.aestronglyMeasurable
  filter_upwards [K.jumps_le μ n] with a h
  simpa only [Real.norm_of_nonneg (show 0 ≤ jumps a by unfold jumps; positivity)] using h

theorem tag_integral (a : Aug X) {f : Aug X → ℝ} (m : Measurable f)
    (i : Integrable (fun y => f (record a y)) (K.k (last a))) :
    ∫ b, f b ∂K.tag a = (∫ y, f (record a y) ∂K.k (last a))/K.L +
      K.remain (last a) * f a := by
  have l : Integrable f ((K.k (last a)).map (record a)) :=
    (integrable_map_measure m.aestronglyMeasurable (m_record _).aemeasurable).mpr i
  have r := integrable_dirac' (a:=a) m.stronglyMeasurable (by finiteness)
  rw [tag_apply,integral_add_measure (l.smul_measure ENNReal.ofReal_ne_top)
    (r.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    smul_eq_mul,smul_eq_mul,ENNReal.toReal_ofReal (inv_pos.mpr K.pos).le,
    ENNReal.toReal_ofReal (K.remain_test.nonneg _),integral_dirac' _ _ m.stronglyMeasurable,
    integral_map (m_record a).aemeasurable m.aestronglyMeasurable,div_eq_inv_mul]

theorem tag_last (a : Aug X) {f : X → ℝ} {M : ℝ} (h : Test f M) :
    ∫ b, f (last b) ∂K.tag a = K.step K f (last a) :=
  K.tag_integral a (f:=fun b => f (last b)) (h.measurable.comp m_last) (h.int _)

theorem tag_jumps (a : Aug X) :
    ∫ b, jumps b ∂K.tag a = jumps a + K.exit (last a)/K.L := by
  have e : (fun y => jumps (record a y)) = fun _ => jumps a+1 := by
    funext y; simp [record,jumps]
  rw [tag_integral K a m_jumps (by rw [e]; exact integrable_const _),e,integral_const,
    smul_eq_mul,remain]
  change K.exit (last a)*(jumps a+1)/K.L + _ = _
  ring

end Rate
end SunHu.Evo

