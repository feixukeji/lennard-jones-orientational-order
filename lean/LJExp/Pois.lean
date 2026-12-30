import LJExp.SuperBox

/-!
# The reference measure on finite configurations

`mQ Λ` is Lebesgue measure divided by `N!` on the configurations of `N` points in `Λ` (the measure
`𝔪_Λ` of the paper), as a measure on `Config`.  For disjoint sets, `mQ (A ∪ B)` is the image of
`mQ A ⊗ mQ B` under the union.  Here `poissonInt Λ` is integration against `e^{-|Λ|} mQ Λ`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LJ.Exp

open LJ LJ.Local

/-! ### Unions -/

/-- The configuration of the points `x i`. -/
def cf {κ : Type*} [Finite κ] (x : κ → Plane) : Config :=
  ⟨range x, fun _ => (finite_range x).subset inter_subset_left⟩

/-- The union of two configurations. -/
def jn (S T : Config) : Config :=
  ⟨T.1 ∪ S.1, fun r => by
    rw [union_inter_distrib_right]
    exact (T.2 r).union (S.2 r)⟩

lemma add_eq_jn (S : Config) {N : ℕ} (x : Fin N → Plane) : S.add x = jn S (cf x) := rfl

/-- The empty configuration. -/
def emp : Config := ⟨∅, fun _ => by simp⟩

lemma jn_emp (S : Config) : jn S emp = S := Config.ext' (empty_union _)

lemma emp_jn (S : Config) : jn emp S = S := Config.ext' (union_empty _)

lemma jn_assoc (S T U : Config) : jn (jn S T) U = jn S (jn T U) :=
  Config.ext' (union_assoc _ _ _).symm

lemma jn_comm (S T : Config) : jn S T = jn T S := Config.ext' (union_comm _ _)

lemma measurableSet_mem : MeasurableSet {p : Config × Plane | p.2 ∈ p.1.1} := by
  have h : Measurable fun p : Config × Plane => p.1.meas {y | y = p.2} :=
    Config.measurable_meas_set (α := Config × Plane) (c := fun p => p.1) (B := fun p => {y | y = p.2})
      measurable_fst (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst))
  have e : {p : Config × Plane | p.2 ∈ p.1.1} = (fun p : Config × Plane => p.1.meas {y | y = p.2}) ⁻¹' {0}ᶜ := by
    ext p
    rw [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff, setOf_eq_eq_singleton,
      p.1.meas_apply (measurableSet_singleton _), Measure.count_eq_zero_iff]
    rw [← ne_eq, ← nonempty_iff_ne_empty, singleton_inter_nonempty]
  rw [e]
  exact h (measurableSet_singleton 0).compl

lemma meas_jn (S T : Config) {B : Set Plane} (hB : MeasurableSet B) :
    (jn S T).meas B = S.meas B + ∫⁻ y, B.indicator (fun y => S.1ᶜ.indicator 1 y) y ∂T.meas := by
  have hS := S.measurableSet_carrier
  have e1 : ∫⁻ y, B.indicator (fun y => S.1ᶜ.indicator (1 : Plane → ℝ≥0∞) y) y ∂T.meas =
      T.meas (B ∩ S.1ᶜ) := by
    rw [lintegral_indicator hB, lintegral_indicator_one hS.compl,
      Measure.restrict_apply hS.compl, inter_comm]
  rw [e1, (jn S T).meas_apply hB, S.meas_apply hB, T.meas_apply (hB.inter hS.compl)]
  have e2 : B ∩ (jn S T).1 = (B ∩ S.1) ∪ (B ∩ S.1ᶜ ∩ T.1) := by
    ext y
    simp only [jn, mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  rw [e2, measure_union ?_ ((hB.inter hS.compl).inter T.measurableSet_carrier)]
  exact disjoint_left.mpr fun y h1 h2 => h2.1.2 h1.2

lemma measurable_jn : Measurable fun p : Config × Config => jn p.1 p.2 := by
  refine Config.measurable_of_meas fun B hB => ?_
  simp only [meas_jn _ _ hB]
  refine (Config.measurable_meas_set (α := Config × Config) (c := fun p => p.1) (B := fun _ => B)
    measurable_fst (measurable_snd hB)).add ?_
  refine Config.measurable_lintegral (α := Config × Config) (c := fun p => p.2) measurable_snd
    (f := fun p y => B.indicator (fun y => p.1.1ᶜ.indicator 1 y) y) ?_
  have h1 : MeasurableSet {q : (Config × Config) × Plane | q.2 ∈ q.1.1.1ᶜ} :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable fun q : (Config × Config) × Plane => (q.1.1, q.2)) measurableSet_mem).compl
  have h2 : MeasurableSet {q : (Config × Config) × Plane | q.2 ∈ B} := measurable_snd hB
  have h3 := (measurable_one (α := ℝ≥0∞) (β := (Config × Config) × Plane)).indicator (h1.inter h2)
  have e : (Function.uncurry fun (p : Config × Config) (y : Plane) =>
      B.indicator (fun y => p.1.1ᶜ.indicator (1 : Plane → ℝ≥0∞) y) y) =
      ({q : (Config × Config) × Plane | q.2 ∈ q.1.1.1ᶜ} ∩
        {q : (Config × Config) × Plane | q.2 ∈ B}).indicator 1 := by
    funext q
    simp only [indicator, mem_inter_iff, mem_ofPred_eq, Function.uncurry]
    by_cases hq : q.2 ∈ B <;> by_cases hq' : q.2 ∈ q.1.1.1 <;> simp [hq, hq']
  rw [e]
  exact h3

/-- A configuration of one point. -/
def sg (y : Plane) : Config := cf fun _ : Fin 1 => y

lemma sg_carrier (y : Plane) : (sg y).1 = {y} := range_const

lemma measurable_sg : Measurable sg := by
  classical
  refine Config.measurable_of_meas fun B hB => ?_
  have e : (fun y => (sg y).meas B) = B.indicator 1 := by
    funext y
    rw [(sg y).meas_apply hB, sg_carrier]
    by_cases hy : y ∈ B
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hy), Measure.count_singleton,
        indicator_of_mem hy]; rfl
    · rw [inter_singleton_eq_empty.mpr hy, measure_empty, indicator_of_notMem hy]
  rw [e]
  exact measurable_one.indicator hB

lemma cf_succ {N : ℕ} (x : Fin (N + 1) → Plane) : cf x = jn (cf fun i : Fin N => x i.succ) (sg (x 0)) := by
  apply Config.ext'
  change range x = (sg (x 0)).1 ∪ range fun i : Fin N => x i.succ
  rw [sg_carrier, Fin.range_fin_succ]
  rfl

lemma measurable_cf (N : ℕ) : Measurable (cf : (Fin N → Plane) → Config) := by
  induction N with
  | zero => exact measurable_of_countable _
  | succ N ih =>
    have e : (cf : (Fin (N + 1) → Plane) → Config) =
        fun x => jn (cf fun i : Fin N => x i.succ) (sg (x 0)) := funext cf_succ
    rw [e]
    have h1 : Measurable fun x : Fin (N + 1) → Plane => cf fun i : Fin N => x i.succ :=
      ih.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ)
    have h2 : Measurable fun x : Fin (N + 1) → Plane => x 0 := measurable_pi_apply 0
    have h3 : Measurable fun x : Fin (N + 1) → Plane => sg (x 0) := measurable_sg.comp h2
    exact measurable_jn.comp (h1.prodMk h3)

lemma cf_comp {κ κ' : Type*} [Finite κ] [Finite κ'] (x : κ' → Plane) (e : κ ≃ κ') :
    cf (fun i => x (e i)) = cf x := Config.ext' (e.surjective.range_comp x)

lemma measurable_cf' (κ : Type*) [Finite κ] : Measurable (cf : (κ → Plane) → Config) := by
  classical
  have := Fintype.ofFinite κ
  have h : (cf : (κ → Plane) → Config) = fun x => cf fun i => x ((Fintype.equivFin κ).symm i) :=
    funext fun x => (cf_comp x (Fintype.equivFin κ).symm).symm
  rw [h]
  exact (measurable_cf _).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)

/-! ### The reference measure -/

/-- Labelled configurations in `Λ`. -/
def lb (κ : Type*) (Λ : Set Plane) : Set (κ → Plane) := univ.pi fun _ => Λ

lemma mem_lb {κ : Type*} {Λ : Set Plane} {x : κ → Plane} : x ∈ lb κ Λ ↔ ∀ i, x i ∈ Λ := by
  simp [lb]

lemma measurableSet_lb (κ : Type*) [Countable κ] {Λ : Set Plane} (hΛ : MeasurableSet Λ) :
    MeasurableSet (lb κ Λ) := MeasurableSet.univ_pi fun _ => hΛ

/-- The integral over labelled configurations. -/
noncomputable def lI (κ : Type*) [Fintype κ] (Λ : Set Plane) (F : Config → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in lb κ Λ, F (cf x)

/-- Relabelling. -/
lemma lI_congr {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ ≃ κ') (Λ : Set Plane)
    (F : Config → ℝ≥0∞) : lI κ Λ F = lI κ' Λ F := by
  classical
  unfold lI
  have h := volume_measurePreserving_piCongrLeft (fun _ : κ' => Plane) e
  have h1 := h.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e).measurableEmbedding
    (fun x => F (cf x)) (lb κ' Λ)
  rw [← h1]
  have hv : ∀ (x : κ → Plane) (i : κ),
      (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) x (e i) = x i :=
    fun x i => Equiv.piCongrLeft_apply_apply (P := fun _ : κ' => Plane) e x i
  have hs : (MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) ⁻¹' lb κ' Λ = lb κ Λ := by
    ext x
    rw [mem_preimage, mem_lb, mem_lb]
    exact ⟨fun h i => by rw [← hv x i]; exact h _, fun h i => by
      obtain ⟨j, rfl⟩ := e.surjective i; rw [hv]; exact h j⟩
  rw [hs]
  refine lintegral_congr fun x => ?_
  congr 1
  rw [← cf_comp ((MeasurableEquiv.piCongrLeft (fun _ : κ' => Plane) e) x) e]
  congr 1
  exact funext fun i => (hv x i).symm

lemma lI_card (κ : Type*) [Fintype κ] (Λ : Set Plane) (F : Config → ℝ≥0∞) :
    lI κ Λ F = lI (Fin (Fintype.card κ)) Λ F := lI_congr (Fintype.equivFin κ) Λ F

/-- Lebesgue measure divided by `N!` on the configurations of `N` points in `Λ`. -/
noncomputable def mQ (Λ : Set Plane) : Measure Config :=
  Measure.sum fun N : ℕ => (N.factorial : ℝ≥0∞)⁻¹ •
    ((volume.restrict (lb (Fin N) Λ)).map (cf : (Fin N → Plane) → Config))

lemma lintegral_mQ {Λ : Set Plane} {F : Config → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ T, F T ∂mQ Λ = ∑' N : ℕ, (N.factorial : ℝ≥0∞)⁻¹ * lI (Fin N) Λ F := by
  unfold mQ
  rw [lintegral_sum_measure]
  refine tsum_congr fun N => ?_
  rw [lintegral_smul_measure, lintegral_map hF (measurable_cf N)]
  rfl

lemma poissonInt_eq {Λ : Set Plane} {F : Config → ℝ≥0∞} (hF : Measurable F) :
    poissonInt Λ (fun _ x => F (cf x)) =
      ENNReal.ofReal (Real.exp (-(volume Λ).toReal)) * ∫⁻ T, F T ∂mQ Λ := by
  rw [lintegral_mQ hF]; rfl

/-- Only configurations of distinct points matter. -/
lemma lintegral_mQ_mono {Λ : Set Plane} (hΛ : MeasurableSet Λ) {F G : Config → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) (h : ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x → (∀ i, x i ∈ Λ) →
      F (cf x) ≤ G (cf x)) : ∫⁻ T, F T ∂mQ Λ ≤ ∫⁻ T, G T ∂mQ Λ := by
  rw [lintegral_mQ hF, lintegral_mQ hG]
  refine ENNReal.tsum_le_tsum fun N => mul_le_mul_right ?_ _
  unfold lI
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' (measurableSet_lb _ hΛ)]
  filter_upwards [ae_injective N] with x hx hx2
  exact h N x hx (mem_lb.mp hx2)

lemma lintegral_mQ_congr {Λ : Set Plane} (hΛ : MeasurableSet Λ) {F G : Config → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) (h : ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x → (∀ i, x i ∈ Λ) →
      F (cf x) = G (cf x)) : ∫⁻ T, F T ∂mQ Λ = ∫⁻ T, G T ∂mQ Λ :=
  le_antisymm (lintegral_mQ_mono hΛ hF hG fun N x h1 h2 => (h N x h1 h2).le)
    (lintegral_mQ_mono hΛ hG hF fun N x h1 h2 => (h N x h1 h2).ge)

/-- Almost every configuration consists of finitely many distinct points in `Λ`. -/
lemma ae_mQ {Λ : Set Plane} (hΛ : MeasurableSet Λ) {p : Config → Prop} (hp : MeasurableSet {T | p T})
    (h : ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x → (∀ i, x i ∈ Λ) → p (cf x)) :
    ∀ᵐ T ∂mQ Λ, p T := by
  have h1 := lintegral_mQ_congr hΛ (F := {T | p T}ᶜ.indicator 1) (G := fun _ => 0)
    (measurable_one.indicator hp.compl) measurable_const fun N x h1 h2 => by
      rw [indicator_of_notMem]
      exact not_not.mpr (h N x h1 h2)
  rw [lintegral_indicator_one hp.compl, lintegral_zero] at h1
  exact h1

lemma mQ_univ {Λ : Set Plane} (hΛ : volume Λ ≠ ⊤) :
    mQ Λ univ = ENNReal.ofReal (Real.exp (volume Λ).toReal) := by
  have h1 := poissonInt_eq (Λ := Λ) (F := fun _ => 1) measurable_const
  rw [poissonInt_one hΛ, lintegral_const, one_mul, Real.exp_neg,
    ENNReal.ofReal_inv_of_pos (Real.exp_pos _)] at h1
  have h2 : ENNReal.ofReal (Real.exp (volume Λ).toReal) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  calc mQ Λ univ = ENNReal.ofReal (Real.exp (volume Λ).toReal) *
        ((ENNReal.ofReal (Real.exp (volume Λ).toReal))⁻¹ * mQ Λ univ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h2 ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [← h1, mul_one]

instance (Λ : Set Plane) : SFinite (mQ Λ) := by unfold mQ; infer_instance

/-! ### Disjoint sets -/

/-- Splitting of the coordinates. -/
lemma lI_split {κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset κ) {A B : Set Plane}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {F : Config → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {x : κ → Plane | (∀ i ∈ s, x i ∈ A) ∧ ∀ i ∉ s, x i ∈ B}, F (cf x) =
      lI s A fun S => lI {i // i ∉ s} B fun T => F (jn S T) := by
  have h := volume_preserving_piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)
  have h1 := h.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)).measurableEmbedding
    (fun z => F (jn (cf z.1) (cf z.2))) (lb s A ×ˢ lb {i // i ∉ s} B)
  have hm : Measurable fun z : (s → Plane) × ({i // i ∉ s} → Plane) => F (jn (cf z.1) (cf z.2)) :=
    hF.comp (measurable_jn.comp (((measurable_cf' _).comp measurable_fst).prodMk
      ((measurable_cf' _).comp measurable_snd)))
  have h2 : ∫⁻ z in lb s A ×ˢ lb {i // i ∉ s} B, F (jn (cf z.1) (cf z.2)) ∂(volume.prod volume) =
      lI s A fun S => lI {i // i ∉ s} B fun T => F (jn S T) := by
    rw [← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
    rfl
  have h3 : ∫⁻ x in (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)) ⁻¹'
      (lb s A ×ˢ lb {i // i ∉ s} B),
      F (jn (cf ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)) x).1)
        (cf ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)) x).2)) =
      ∫⁻ z in lb s A ×ˢ lb {i // i ∉ s} B, F (jn (cf z.1) (cf z.2)) ∂(volume.prod volume) := by
    rw [Measure.volume_eq_prod] at h1
    convert h1
  rw [← h2]
  refine Eq.trans ?_ h3
  have e : {x : κ → Plane | (∀ i ∈ s, x i ∈ A) ∧ ∀ i ∉ s, x i ∈ B} =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => Plane) (fun i => i ∈ s)) ⁻¹'
        (lb s A ×ˢ lb {i // i ∉ s} B) := by
    ext x
    rw [mem_preimage, mem_prod, mem_lb, mem_lb]
    exact ⟨fun hx => ⟨fun i => hx.1 i.1 i.2, fun i => hx.2 i.1 i.2⟩,
      fun hx => ⟨fun i hi => hx.1 ⟨i, hi⟩, fun i hi => hx.2 ⟨i, hi⟩⟩⟩
  rw [e]
  refine lintegral_congr fun x => ?_
  congr 1
  apply Config.ext'
  change range x = range (fun i : {i // i ∉ s} => x i) ∪ range fun i : s => x i
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨i, rfl⟩

lemma lI_union {k : ℕ} {A B : Set Plane} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) {F : Config → ℝ≥0∞} (hF : Measurable F) :
    lI (Fin k) (A ∪ B) F = ∑ s : Finset (Fin k), lI (Fin s.card) A fun S =>
      lI (Fin (k - s.card)) B fun T => F (jn S T) := by
  classical
  have hcov : lb (Fin k) (A ∪ B) =
      ⋃ s : Finset (Fin k), {x : Fin k → Plane | (∀ i ∈ s, x i ∈ A) ∧ ∀ i ∉ s, x i ∈ B} := by
    ext x
    rw [mem_lb, mem_iUnion]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i => x i ∈ A, fun i hi => (Finset.mem_filter.mp hi).2, fun i hi => ?_⟩
      exact (hx i).resolve_left fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rintro ⟨s, h1, h2⟩ i
      by_cases hi : i ∈ s
      · exact Or.inl (h1 i hi)
      · exact Or.inr (h2 i hi)
  have hms : ∀ s : Finset (Fin k),
      MeasurableSet {x : Fin k → Plane | (∀ i ∈ s, x i ∈ A) ∧ ∀ i ∉ s, x i ∈ B} := by
    intro s
    have e : {x : Fin k → Plane | (∀ i ∈ s, x i ∈ A) ∧ ∀ i ∉ s, x i ∈ B} =
        (⋂ i ∈ s, (fun x : Fin k → Plane => x i) ⁻¹' A) ∩
          ⋂ i, ⋂ (_ : i ∉ s), (fun x : Fin k → Plane => x i) ⁻¹' B := by
      ext x; simp
    rw [e]
    exact (Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i hA).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply i hB)
  have hdis : Pairwise (Function.onFun Disjoint fun s : Finset (Fin k) =>
      {x : Fin k → Plane | (∀ i ∈ s, x i ∈ A) ∧ ∀ i ∉ s, x i ∈ B}) := by
    intro s t hst
    refine disjoint_left.mpr fun x h1 h2 => hst ?_
    have key : ∀ s' t' : Finset (Fin k), (∀ i ∈ s', x i ∈ A) → (∀ i ∉ t', x i ∈ B) → s' ⊆ t' := by
      intro s' t' h3 h4 i hi
      by_contra hc
      exact disjoint_left.mp hd (h3 i hi) (h4 i hc)
    exact Finset.Subset.antisymm (key s t h1.1 h2.2) (key t s h2.1 h1.2)
  unfold lI
  rw [hcov, lintegral_iUnion hms hdis, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lI_split s hA hB hF, lI_card]
  have hc : Fintype.card {i // i ∉ s} = k - s.card := by
    rw [Fintype.card_subtype_compl]; simp
  rw [Fintype.card_coe]
  refine lintegral_congr fun x => ?_
  change lI {i // i ∉ s} B (fun T => F (jn (cf x) T)) = lI (Fin (k - s.card)) B fun T => F (jn (cf x) T)
  rw [lI_card, hc]

/-- The reference measure factorises over disjoint sets. -/
theorem lintegral_mQ_union {A B : Set Plane} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) {F : Config → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ U, F U ∂mQ (A ∪ B) = ∫⁻ S, ∫⁻ T, F (jn S T) ∂mQ B ∂mQ A := by
  classical
  have hFj : Measurable fun p : Config × Config => F (jn p.1 p.2) := hF.comp measurable_jn
  set D : ℕ → ℕ → ℝ≥0∞ := fun j l => lI (Fin j) A fun S => lI (Fin l) B fun T => F (jn S T) with hD
  have hinner : ∀ S, ∫⁻ T, F (jn S T) ∂mQ B =
      ∑' l : ℕ, (l.factorial : ℝ≥0∞)⁻¹ * lI (Fin l) B fun T => F (jn S T) := fun S =>
    lintegral_mQ (hFj.comp (measurable_const.prodMk measurable_id))
  have hlm : ∀ l : ℕ, Measurable fun S : Config => lI (Fin l) B fun T => F (jn S T) := by
    intro l
    unfold lI
    exact Measurable.lintegral_prod_right'
      (f := fun q : Config × (Fin l → Plane) => F (jn q.1 (cf q.2)))
      (hFj.comp (measurable_fst.prodMk ((measurable_cf l).comp measurable_snd)))
  have hR : ∫⁻ S, ∫⁻ T, F (jn S T) ∂mQ B ∂mQ A =
      ∑' j : ℕ, ∑' l : ℕ, (j.factorial : ℝ≥0∞)⁻¹ * ((l.factorial : ℝ≥0∞)⁻¹ * D j l) := by
    rw [lintegral_mQ hFj.lintegral_prod_right']
    refine tsum_congr fun j => ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    unfold lI
    simp only [hinner]
    have hlm2 : ∀ l : ℕ, Measurable fun x : Fin j → Plane =>
        (l.factorial : ℝ≥0∞)⁻¹ * lI (Fin l) B fun T => F (jn (cf x) T) := fun l =>
      ((hlm l).comp (measurable_cf j)).const_mul _
    rw [lintegral_tsum fun l => (hlm2 l).aemeasurable]
    refine tsum_congr fun l => ?_
    have hlm3 : Measurable fun x : Fin j → Plane => lI (Fin l) B fun T => F (jn (cf x) T) :=
      (hlm l).comp (measurable_cf j)
    rw [lintegral_const_mul _ hlm3]
    rfl
  rw [hR, lintegral_mQ hF]
  have h1 : (∑' j : ℕ, ∑' l : ℕ, (j.factorial : ℝ≥0∞)⁻¹ * ((l.factorial : ℝ≥0∞)⁻¹ * D j l)) =
      ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k,
        (p.1.factorial : ℝ≥0∞)⁻¹ * ((p.2.factorial : ℝ≥0∞)⁻¹ * D p.1 p.2) := by
    rw [← ENNReal.tsum_prod (f := fun j l : ℕ => (j.factorial : ℝ≥0∞)⁻¹ * ((l.factorial : ℝ≥0∞)⁻¹ * D j l)),
      ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun k => ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal k) fun p =>
      (p.1.factorial : ℝ≥0∞)⁻¹ * ((p.2.factorial : ℝ≥0∞)⁻¹ * D p.1 p.2)]
    rfl
  rw [h1]
  refine tsum_congr fun k => ?_
  rw [lI_union hA hB hd hF]
  have h2 : ∑ s : Finset (Fin k), D s.card (k - s.card) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * D j (k - j) := by
    have := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin k)))
      (fun j => D j (k - j))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul]
  change (k.factorial : ℝ≥0∞)⁻¹ * ∑ s : Finset (Fin k), D s.card (k - s.card) = _
  rw [h2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (i.factorial : ℝ≥0∞)⁻¹ * ((j.factorial : ℝ≥0∞)⁻¹ * D i j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h3 : (k.factorial : ℝ≥0∞)⁻¹ * (k.choose j : ℝ≥0∞) =
      (j.factorial : ℝ≥0∞)⁻¹ * ((k - j).factorial : ℝ≥0∞)⁻¹ := by
    have h4 : (k.choose j : ℝ≥0∞) * (j.factorial * (k - j).factorial) = k.factorial := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have p1 : (j.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have p2 : ((k - j).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (k - j).factorial_ne_zero
    have p3 : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [← ENNReal.mul_inv (Or.inl p1) (Or.inr p2)]
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, h4]
    exact ENNReal.inv_mul_cancel p3 (ENNReal.natCast_ne_top _)
  rw [← mul_assoc, h3, mul_assoc]

end LJ.Exp
