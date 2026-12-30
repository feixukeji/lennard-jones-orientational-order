import SunHu.EvoStage

/-! Transition kernels and transport of joint laws over multiple
stages, including auxiliary mark refreshes. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace SunHu.Evo
variable {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]

namespace Rate
variable (K : Rate X) (μ : Measure X)

def path : ℕ → Kernel X (Aug X)
  | 0 => Kernel.deterministic start m_start
  | i+1 => K.tag ∘ₖ path i

theorem mixture (i : ℕ) : μ.bind (K.path i) = K.walk μ i := by
  induction i with
  | zero =>
    ext S m
    rw [path,walk,Measure.bind_apply m (Kernel.measurable _).aemeasurable,
      Measure.map_apply m_start m,←lintegral_indicator_one (m_start m)]
    apply lintegral_congr
    intro x
    rw [Kernel.deterministic_apply,Measure.dirac_apply' _ m]
    by_cases h : start x ∈ S
    · rw [indicator_of_mem h,indicator_of_mem (show x ∈ start ⁻¹' S from h)]; rfl
    · rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ start ⁻¹' S from h)]
  | succ i ih =>
    rw [walk,←ih,Measure.bind_bind ((K.path i).measurable.aemeasurable)
      K.tag.measurable.aemeasurable,path]
    rfl

def clock : Kernel X (Aug X) :=
  ⟨fun x => Measure.sum fun i => ENNReal.ofReal (weight (K.L*1) i) • K.path i x,by
    apply Measure.measurable_of_measurable_coe
    intro S m
    simp only [Measure.sum_apply _ m,Measure.smul_apply,smul_eq_mul]
    exact Measurable.tsum fun i => measurable_const.mul ((K.path i).measurable_coe m)⟩

theorem clock_bind : μ.bind K.clock = K.trace μ 1 := by
  ext S m
  rw [Measure.bind_apply m K.clock.measurable.aemeasurable,trace,Measure.sum_apply _ m]
  change (∫⁻ x, (Measure.sum fun i => ENNReal.ofReal (weight (K.L*1) i) • K.path i x) S ∂μ) = _
  simp only [Measure.sum_apply _ m,Measure.smul_apply,smul_eq_mul,←K.mixture μ]
  have q (i) : Measurable (fun x => ENNReal.ofReal (weight (K.L*1) i) * K.path i x S) :=
    measurable_const.mul ((K.path i).measurable_coe m)
  rw [lintegral_tsum (fun i => (q i).aemeasurable)]
  exact tsum_congr fun i => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Measure.bind_apply m (K.path i).measurable.aemeasurable]

theorem clock_eq (x : X) : K.clock x = K.trace (Measure.dirac x) 1 := by
  rw [←clock_bind,Measure.dirac_bind K.clock.measurable]

instance clock_markov : IsMarkovKernel K.clock := by
  constructor
  intro x
  rw [clock_eq]
  exact K.trace_prob _ zero_le_one

def advance := K.clock.map last

instance advance_markov : IsMarkovKernel K.advance := by
  constructor
  intro x
  rw [advance,Kernel.map_apply _ m_last,clock_eq]
  exact K.law_prob _ zero_le_one

theorem advance_law : μ.bind K.advance = K.law μ 1 := by
  ext S m
  rw [Measure.bind_apply m K.advance.measurable.aemeasurable,law,
    Measure.map_apply m_last m,←clock_bind,Measure.bind_apply (m_last m) K.clock.measurable.aemeasurable]
  exact lintegral_congr fun x => by rw [advance,Kernel.map_apply _ m_last,Measure.map_apply m_last m]

end Rate

/-- A measurable edit cost, with no integrability assumption on the
endpoints of a joint distribution. -/
structure Cost (B : Type*) [MeasurableSpace B] where
  d : B → B → ℝ≥0∞
  measurable : Measurable (Function.uncurry d)
  refl : ∀ x, d x x = 0
  triangle : ∀ x y z, d x z ≤ d x y + d y z

def Coupled (D : Cost B) (P : Measure B) (Q : Measure X) (o : X → B) (L : ℝ≥0∞) : Prop :=
  ∃ γ : Measure (B × X), IsProbabilityMeasure γ ∧ γ.fst = P ∧ γ.snd = Q ∧
    (∫⁻ w, D.d w.1 (o w.2) ∂γ) ≤ L

variable {D : Cost B} {P : Measure B} {Q : Measure X} {o : X → B} {L : ℝ≥0∞}

theorem Coupled.mono {M : ℝ≥0∞} (h : Coupled D P Q o L) (e : L ≤ M) : Coupled D P Q o M := by
  obtain ⟨γ,q,a,b,t⟩ := h
  exact ⟨γ,q,a,b,t.trans e⟩

theorem Coupled.bind (h : Coupled D P Q o L) (κ : Kernel X Y) [IsMarkovKernel κ]
    (mo : Measurable o) {v : Y → B} (mv : Measurable v) {M : ℝ≥0∞}
    (e : (∫⁻ x, ∫⁻ y, D.d (o x) (v y) ∂κ x ∂Q) ≤ M) :
    Coupled D P (Q.bind κ) v (L+M) := by
  obtain ⟨γ,q,a,b,t⟩ := h
  let α : Kernel (B × X) Y := κ.comap (Prod.snd : B × X → X) measurable_snd
  let ρ := γ ⊗ₘ α
  let project := fun w : (B × X) × Y => (w.1.1,w.2)
  have mproject : Measurable project := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have m (S) (hs : MeasurableSet S) : Measurable (fun x => κ x S) := κ.measurable_coe hs
  have u : (ρ.map project).fst = P := by
    rw [Measure.fst,Measure.map_map measurable_fst mproject]
    change ρ.map (Prod.fst ∘ Prod.fst) = _
    rw [←Measure.map_map measurable_fst measurable_fst]
    change ρ.fst.fst = _
    rw [show ρ.fst = γ from Measure.fst_compProd _ _,a]
  have r : (ρ.map project).snd = Q.bind κ := by
    rw [Measure.snd,Measure.map_map measurable_snd mproject]
    change ρ.snd = _
    rw [show ρ.snd = γ.bind α from Measure.snd_compProd _ _,←b,Measure.snd]
    ext S hs
    rw [Measure.bind_apply hs α.measurable.aemeasurable,Measure.bind_apply hs κ.measurable.aemeasurable,
      lintegral_map (m S hs) measurable_snd]
    rfl
  have pr : IsProbabilityMeasure (ρ.map project) :=
    ⟨by rw [Measure.map_apply mproject MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨_,pr,u,r,?_⟩
  have mt : Measurable (fun w : B × Y => D.d w.1 (v w.2)) :=
    D.measurable.comp (measurable_fst.prodMk (mv.comp measurable_snd))
  rw [lintegral_map mt mproject]
  let F := fun w : B × X => D.d w.1 (o w.2)
  let G := fun w : (B × X) × Y => D.d (o w.1.2) (v w.2)
  have mf : Measurable F := D.measurable.comp (measurable_fst.prodMk (mo.comp measurable_snd))
  have mg : Measurable G := D.measurable.comp
    ((mo.comp (measurable_snd.comp measurable_fst)).prodMk (mv.comp measurable_snd))
  apply le_trans (b:=∫⁻ w, F w.1 + G w ∂ρ) (lintegral_mono
    (fun w => D.triangle _ (o w.1.2) _))
  rw [lintegral_add_left (f:=fun w : (B × X) × Y => F w.1) (mf.comp measurable_fst)]
  apply add_le_add
  · rw [←lintegral_map mf measurable_fst]
    change (∫⁻ _, _ ∂ρ.fst) ≤ _
    rw [show ρ.fst = γ from Measure.fst_compProd _ _]
    exact t
  · have mh : Measurable (fun x => ∫⁻ y, D.d (o x) (v y) ∂κ x) :=
      Measurable.lintegral_kernel_prod_right' (D.measurable.comp
        ((mo.comp measurable_fst).prodMk (mv.comp measurable_snd)))
    rw [←b,Measure.snd,lintegral_map mh measurable_snd] at e
    unfold ρ
    rw [Measure.lintegral_compProd mg]
    exact e


/-- Mark refreshes may change every mark and even the type of the
state while leaving the observed particle set unchanged. -/
theorem Coupled.refresh (h : Coupled D P Q o L) (κ : Kernel X Y) [IsMarkovKernel κ]
    (mo : Measurable o) {v : Y → B} (mv : Measurable v)
    (preserves : ∀ᵐ x ∂Q, ∀ᵐ y ∂κ x, v y = o x) :
    Coupled D P (Q.bind κ) v L := by
  suffices Coupled D P (Q.bind κ) v (L+0) by simpa using this
  apply h.bind κ mo mv
  apply le_of_eq
  apply (lintegral_congr_ae (g:=fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [preserves] with x hx
  apply (lintegral_congr_ae (g:=fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [hx] with y hy
  exact (congrArg (D.d (o x)) hy).trans (D.refl _)

theorem Coupled.advance [IsProbabilityMeasure Q] (h : Coupled D P Q o L)
    (K : Rate X) (mo : Measurable o) {cap : ℝ} (nn : 0 ≤ cap)
    (edges : ∀ x, ∀ᵐ y ∂K.k x, D.d (o x) (o y) ≤ ENNReal.ofReal cap) :
    Coupled D P (K.law Q 1) o
      (L + ENNReal.ofReal (cap * (∫ a, jumps a ∂K.trace Q 1))) := by
  rw [←K.advance_law Q]
  apply h.bind K.advance mo mo
  have m : Measurable (fun a : Aug X => ENNReal.ofReal (cap*jumps a)) :=
    (measurable_const.mul m_jumps).ennreal_ofReal
  rw [←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((K.count_integrable Q zero_le_one).const_mul _) (ae_of_all _
      (fun _ => mul_nonneg nn (Nat.cast_nonneg _))),
    ←K.clock_bind Q,Measure.lintegral_bind K.clock.measurable.aemeasurable m.aemeasurable]
  apply lintegral_mono
  intro x
  change (∫⁻ y, D.d (o x) (o y) ∂K.advance x) ≤ _
  have g : Measurable (fun y => D.d (o x) (o y)) :=
    D.measurable.comp (measurable_const.prodMk mo)
  rw [Rate.advance,Kernel.map_apply _ m_last,lintegral_map g m_last]
  change (∫⁻ a, D.d (o x) (o (last a)) ∂K.clock x) ≤
    ∫⁻ a, ENNReal.ofReal (cap*jumps a) ∂K.clock x
  rw [K.clock_eq x]
  apply lintegral_mono_ae
  let t (a : Aug X) := D.d (o x) (o (last a)) ≤ ENNReal.ofReal (cap*jumps a)
  have mt : MeasurableSet {a | t a} := measurableSet_le (g.comp m_last) m
  apply K.preserve (Measure.dirac x) (P:=t) mt _ _ 1
  · apply (ae_dirac_iff (m_start mt)).mpr
    change D.d (o x) (o x) ≤ _
    rw [D.refl]; exact zero_le
  · intro a ha
    filter_upwards [edges (last a)] with y hy
    apply (D.triangle (o x) (o (last a)) (o y)).trans
    apply (add_le_add ha hy).trans
    rw [←ENNReal.ofReal_add (mul_nonneg nn (show 0 ≤ jumps a from Nat.cast_nonneg _)) nn]
    apply ENNReal.ofReal_le_ofReal
    simp [jumps,record,mul_add]

theorem Coupled.diagonal (P : Measure B) [IsProbabilityMeasure P] (D : Cost B) :
    Coupled D P P id 0 := by
  let δ := fun w : B => (w,w)
  have m : Measurable δ := measurable_id.prodMk measurable_id
  have p : IsProbabilityMeasure (P.map δ) :=
    ⟨by rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨_,p,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst m]
    exact Measure.map_id
  · rw [Measure.snd,Measure.map_map measurable_snd m]
    exact Measure.map_id
  · rw [lintegral_map (f:=fun x : B × B => D.d x.1 (id x.2)) D.measurable m]
    simp [δ,D.refl]

end SunHu.Evo

