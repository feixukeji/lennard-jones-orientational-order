import LJExp.Extend
import LJLocal.GibbsDefect
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # Existence and compactness of Gibbs states: the space of configurations is standard Borel

A configuration is coded by the ordered lists of its particles in the unit squares. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace LJ.Low.Gin
open LJ LJ.Local

/-- An injective measurable function on the plane. -/
noncomputable def ord : Plane → ℝ := embeddingReal Plane

lemma ord_inj : Function.Injective ord := (measurableEmbedding_embeddingReal Plane).injective
lemma ord_meas : Measurable ord := (measurableEmbedding_embeddingReal Plane).measurable

/-- The codes. -/
def Code : Set (ℤ × ℤ → ℕ × (ℕ → Plane)) :=
  {d | ∀ r, (∀ i, i < (d r).1 → Exp.idx ((d r).2 i) = r) ∧ (∀ i, (d r).1 ≤ i → (d r).2 i = 0) ∧
    ∀ i j, i < j → j < (d r).1 → ord ((d r).2 i) < ord ((d r).2 j)}

lemma measurableSet_Code : MeasurableSet Code := by
  have a : ∀ r : ℤ × ℤ, Measurable fun d : ℤ × ℤ → ℕ × (ℕ → Plane) => (d r).1 := fun r => measurable_fst.comp (measurable_pi_apply r)
  have b : ∀ (r : ℤ × ℤ) i, Measurable fun d : ℤ × ℤ → ℕ × (ℕ → Plane) => (d r).2 i := fun r i =>
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply r))
  have e : Code = ⋂ r, ((⋂ i : ℕ, {d | i < (d r).1 → Exp.idx ((d r).2 i) = r}) ∩ (⋂ i : ℕ, {d | (d r).1 ≤ i → (d r).2 i = 0}) ∩
      ⋂ i : ℕ, ⋂ j : ℕ, {d | i < j → j < (d r).1 → ord ((d r).2 i) < ord ((d r).2 j)}) := by
    ext d; simp only [Code, Set.mem_ofPred_eq, mem_iInter, mem_inter_iff, and_assoc]
  rw [e]
  refine MeasurableSet.iInter fun r => ((MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => ?_)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · have h1 : MeasurableSet {d : ℤ × ℤ → ℕ × (ℕ → Plane) | i < (d r).1} := measurableSet_lt measurable_const (a r)
    have h2 : MeasurableSet {d : ℤ × ℤ → ℕ × (ℕ → Plane) | Exp.idx ((d r).2 i) = r} := by
      have : {d : ℤ × ℤ → ℕ × (ℕ → Plane) | Exp.idx ((d r).2 i) = r} = (fun d => (d r).2 i) ⁻¹' Local.square (intPt r) 1 := by
        ext d; exact Exp.mem_cell_iff.symm
      rw [this]; exact b r i (measurableSet_square _ _)
    exact h1.imp h2
  · exact (measurableSet_le (a r) measurable_const).imp (measurableSet_eq_fun (b r i) measurable_const)
  · by_cases hij : i < j
    · simp only [hij, true_imp_iff]
      exact (measurableSet_lt measurable_const (a r)).imp (measurableSet_lt (ord_meas.comp (b r i)) (ord_meas.comp (b r j)))
    · simp only [hij, false_imp_iff]; exact MeasurableSet.univ

lemma decode_fin (d : ℤ × ℤ → ℕ × (ℕ → Plane)) (h : d ∈ Code) (ρ : ℝ) :
    ({z | ∃ r, ∃ i < (d r).1, (d r).2 i = z} ∩ Metric.closedBall 0 ρ).Finite := by
  obtain ⟨B, hB⟩ : ∃ B : Finset (ℤ × ℤ), ∀ z ∈ Metric.closedBall (0 : Plane) ρ, Exp.idx z ∈ B := by
    obtain ⟨L, hL⟩ := exists_nat_ge ρ
    exact ⟨Exp.boxR L, fun _ hx => Exp.mem_box.mp (Exp.ball_subset_box hL hx)⟩
  refine (B.finite_toSet.biUnion fun r _ => (Set.finite_lt_nat (d r).1).image (d r).2).subset ?_
  rintro z ⟨⟨r, i, hi, rfl⟩, hz⟩
  have := hB _ hz
  rw [(h r).1 i hi] at this
  exact mem_iUnion₂.mpr ⟨r, this, i, hi, rfl⟩

/-- The configuration with a given code. -/
def decode (d : Code) : Config := ⟨{z | ∃ r, ∃ i < (d.1 r).1, (d.1 r).2 i = z}, decode_fin d.1 d.2⟩

lemma decode_sq (d : Code) (r : ℤ × ℤ) {z : Plane} (hz : z ∈ (decode d).1) (h : Exp.idx z = r) : ∃ i < (d.1 r).1, (d.1 r).2 i = z := by
  obtain ⟨r', i, hi, rfl⟩ := hz
  rw [(d.2 r').1 i hi] at h
  subst h; exact ⟨i, hi, rfl⟩

lemma code_strictMono (d : Code) (r : ℤ × ℤ) : StrictMono fun i : Fin (d.1 r).1 => ord ((d.1 r).2 i) := fun i j hij => (d.2 r).2.2 i j hij j.2

lemma decode_inj : Function.Injective decode := by
  intro d e hde
  refine Subtype.ext (funext fun r => ?_)
  have hr : ∀ (d e : Code), decode d = decode e → ∀ i < (d.1 r).1, ∃ j < (e.1 r).1, (e.1 r).2 j = (d.1 r).2 i := fun d e hde i hi => by
    have h1 : (d.1 r).2 i ∈ (decode d).1 := ⟨r, i, hi, rfl⟩
    rw [hde] at h1
    exact decode_sq e r h1 ((d.2 r).1 i hi)
  have hs : ∀ (d : Code), range (fun i : Fin (d.1 r).1 => ord ((d.1 r).2 i)) = ord '' {z | ∃ i < (d.1 r).1, (d.1 r).2 i = z} := fun d => by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, i.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  have hsets : {z | ∃ i < (d.1 r).1, (d.1 r).2 i = z} = {z | ∃ i < (e.1 r).1, (e.1 r).2 i = z} := by
    ext z; constructor
    · rintro ⟨i, hi, rfl⟩; exact hr d e hde i hi
    · rintro ⟨i, hi, rfl⟩; exact hr e d hde.symm i hi
  have hrange := (hs d).trans ((congrArg (ord '' ·) hsets).trans (hs e).symm)
  have hcard : (d.1 r).1 = (e.1 r).1 := by
    have h1 := Set.card_range_of_injective (code_strictMono d r).injective
    have h2 := Set.card_range_of_injective (code_strictMono e r).injective
    rw [Fintype.card_fin] at h1 h2
    rw [← h1, ← h2]
    simp only [hrange]
  refine Prod.ext hcard (funext fun i => ?_)
  by_cases hi : i < (d.1 r).1
  · have hm : StrictMono fun i : Fin (d.1 r).1 => ord ((e.1 r).2 i) := fun i j hij => (e.2 r).2.2 i j hij (hcard ▸ j.2)
    have hr2 : range (fun i : Fin (d.1 r).1 => ord ((e.1 r).2 i)) = range (fun i : Fin (e.1 r).1 => ord ((e.1 r).2 i)) := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, hcard ▸ i.2⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i, hcard.symm ▸ i.2⟩, rfl⟩
    have := (StrictMono.range_inj_of_wellFoundedLT (code_strictMono d r) hm).mp (hrange.trans hr2.symm)
    exact ord_inj (congrFun this ⟨i, hi⟩)
  · rw [(d.2 r).2.1 i (not_lt.mp hi), (e.2 r).2.1 i (hcard ▸ not_lt.mp hi)]

lemma sq_fin (S : Config) (r : ℤ × ℤ) : (S.1 ∩ {z | Exp.idx z = r}).Finite := by
  refine (S.2 (‖intPt r‖ + 2)).subset fun z hz => ⟨hz.1, ?_⟩
  have h1 := square_subset_ball (intPt r) 1 (Exp.mem_cell_iff.mpr hz.2)
  rw [Metric.mem_closedBall, dist_eq_norm] at h1
  rw [mem_closedBall_zero_iff]
  have := norm_sub_norm_le z (intPt r)
  linarith

lemma decode_surj : Function.Surjective decode := by
  classical
  intro S
  have key : ∀ r : ℤ × ℤ, ∃ p : ℕ × (ℕ → Plane), (∀ i, i < p.1 → p.2 i ∈ S.1 ∧ Exp.idx (p.2 i) = r) ∧ (∀ i, p.1 ≤ i → p.2 i = 0) ∧
      (∀ i j, i < j → j < p.1 → ord (p.2 i) < ord (p.2 j)) ∧ ∀ z ∈ S.1, Exp.idx z = r → ∃ i < p.1, p.2 i = z := fun r => by
    set A := (sq_fin S r).toFinset with hA
    have hAm : ∀ z, z ∈ A ↔ z ∈ S.1 ∧ Exp.idx z = r := fun z => by rw [hA, Set.Finite.mem_toFinset]; rfl
    set B := A.image ord with hB
    set f := B.orderEmbOfFin rfl with hf
    have hf1 : ∀ i, ∃ z ∈ A, ord z = f i := fun i => Finset.mem_image.mp (B.orderEmbOfFin_mem rfl i)
    choose g hg1 hg2 using hf1
    refine ⟨⟨B.card, fun i => if h : i < B.card then g ⟨i, h⟩ else 0⟩, fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_, fun z hz hzr => ?_⟩
    · simp only [hi, dite_true]; exact (hAm _).mp (hg1 _)
    · simp only [not_lt.mpr hi, dite_false]
    · simp only [hj, hij.trans hj, dite_true, hg2]; exact f.strictMono hij
    · have h1 : ord z ∈ B := Finset.mem_image_of_mem _ ((hAm z).mpr ⟨hz, hzr⟩)
      have h2 : ord z ∈ range f := by rw [hf, B.range_orderEmbOfFin rfl]; exact h1
      obtain ⟨i, hi⟩ := h2
      refine ⟨i, i.2, ?_⟩
      simp only [i.2, dite_true]
      exact ord_inj ((hg2 i).trans hi)
  choose p h1 h2 h3 h4 using key
  refine ⟨⟨p, fun r => ⟨fun i hi => (h1 r i hi).2, h2 r, h3 r⟩⟩, Config.ext' ?_⟩
  ext z; constructor
  · rintro ⟨r, i, hi, rfl⟩; exact (h1 r i hi).1
  · intro hz
    obtain ⟨i, hi, h⟩ := h4 _ z hz rfl
    exact ⟨_, i, hi, h⟩

open Classical in
lemma decode_meas_sq (d : Code) (r : ℤ × ℤ) {B : Set Plane} (hB : MeasurableSet B) :
    (decode d).meas (B ∩ Local.square (intPt r) 1) = ∑' i : ℕ, if i < (d.1 r).1 ∧ (d.1 r).2 i ∈ B then 1 else 0 := by
  classical
  rw [Config.meas_apply _ (hB.inter (measurableSet_square _ _))]
  have e : B ∩ Local.square (intPt r) 1 ∩ (decode d).1 = (((Finset.range (d.1 r).1).filter fun i => (d.1 r).2 i ∈ B).image (d.1 r).2 : Finset Plane) := by
    ext z
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨i, hi, rfl⟩ := decode_sq d r h3 (Exp.mem_cell_iff.mp h2)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h1⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at h1
      exact ⟨⟨h2, Exp.mem_cell_iff.mpr ((d.2 r).1 i h1)⟩, r, i, h1, rfl⟩
  rw [e, Measure.count_apply_finset, Finset.card_image_of_injOn, tsum_eq_sum (s := Finset.range (d.1 r).1) (fun i hi => by
    rw [Finset.mem_range] at hi; simp [hi]), Finset.card_filter, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h : (d.1 r).2 i ∈ B <;> simp [h, hi]
  · intro i hi j hj hij
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have := (code_strictMono d r).injective (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) (congrArg ord hij)
    exact congrArg Fin.val this

lemma measurable_decode : Measurable decode := by
  classical
  refine Config.measurable_of_meas fun B hB => ?_
  have h : ∀ d : Code, (decode d).meas B = ∑' r : ℤ × ℤ, ∑' i : ℕ, if i < (d.1 r).1 ∧ (d.1 r).2 i ∈ B then 1 else 0 := fun d => by
    have e : B = ⋃ r : ℤ × ℤ, B ∩ Local.square (intPt r) 1 := by
      ext z; rw [mem_iUnion]
      exact ⟨fun h => ⟨Exp.idx z, h, Exp.mem_cell_iff.mpr rfl⟩, fun ⟨r, h, _⟩ => h⟩
    conv_lhs => rw [e]
    rw [measure_iUnion (fun r r' hne => Set.disjoint_left.mpr fun z h h' => hne ((Exp.mem_cell_iff.mp h.2).symm.trans (Exp.mem_cell_iff.mp h'.2)))
      fun r => hB.inter (measurableSet_square _ _)]
    exact tsum_congr fun r => decode_meas_sq d r hB
  simp only [h]
  refine Measurable.tsum fun r => Measurable.tsum fun i => ?_
  have a : Measurable fun d : Code => (d.1 r).1 := measurable_fst.comp ((measurable_pi_apply r).comp measurable_subtype_coe)
  have b : Measurable fun d : Code => (d.1 r).2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp ((measurable_pi_apply r).comp measurable_subtype_coe))
  exact Measurable.ite ((measurableSet_lt measurable_const a).inter (b hB)) measurable_const measurable_const

instance : MeasurableSpace.CountablySeparated Config := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Plane
  let E : Set (Set Config) := range fun p : D × ℕ => {S : Config | S.meas (Metric.ball p.1.1 (1 / ((p.2 : ℝ) + 1))) = 0}
  have := hDc.to_subtype
  have key : ∀ S T : Config, (∀ A ∈ E, S ∈ A ↔ T ∈ A) → S.1 ⊆ T.1 := by
    intro S T h x hx
    by_contra hxT
    have hcl : IsClosed (T.1 ∩ Metric.closedBall 0 (‖x‖ + 1)) := (T.2 _).isClosed
    have hopen : (Metric.ball x 1 ∩ (T.1 ∩ Metric.closedBall 0 (‖x‖ + 1))ᶜ) ∈ 𝓝 x :=
      (Metric.isOpen_ball.inter hcl.isOpen_compl).mem_nhds ⟨Metric.mem_ball_self one_pos, fun h => hxT h.1⟩
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hopen
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨d, hd, hdx⟩ := hDd.exists_dist_lt x (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
    have h1 := h _ ⟨(⟨d, hd⟩, j), rfl⟩
    have h2 : S.meas (Metric.ball d (1 / ((j : ℝ) + 1))) ≠ 0 := (S.meas_ne_zero_iff _).mpr ⟨x, hx, hdx⟩
    have h3 : T.meas (Metric.ball d (1 / ((j : ℝ) + 1))) ≠ 0 := fun h' => h2 (h1.mpr h')
    obtain ⟨y, hy, hyd⟩ := (T.meas_ne_zero_iff _).mp h3
    have h4 : dist y x < ε := by
      have := dist_triangle y d x
      rw [Metric.mem_ball] at hyd
      rw [dist_comm] at hdx
      linarith
    obtain ⟨h5, h6⟩ := hb (Metric.mem_ball.mpr h4)
    refine h6 ⟨hy, ?_⟩
    rw [mem_closedBall_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at h5
    have := norm_sub_norm_le y x
    linarith
  refine ⟨⟨E, countable_range _, ?_, fun S _ T _ h => Config.ext' ((key S T h).antisymm (key T S fun A hA => (h A hA).symm))⟩⟩
  rintro _ ⟨p, rfl⟩
  exact (Config.measurable_meas_set (B := fun _ => Metric.ball p.1.1 (1 / ((p.2 : ℝ) + 1))) measurable_id (measurable_snd (measurableSet_ball (x := p.1.1) (ε := 1 / ((p.2 : ℝ) + 1))))) (measurableSet_singleton 0)

/-- **The space of configurations is standard Borel.** -/
instance : StandardBorelSpace Config := by
  have i1 : StandardBorelSpace (ℕ → Plane) := inferInstance
  have i2 : StandardBorelSpace (ℕ × (ℕ → Plane)) := inferInstance
  have i3 : StandardBorelSpace (ℤ × ℤ → ℕ × (ℕ → Plane)) := inferInstance
  have := measurableSet_Code.standardBorel
  have h := measurable_decode.measurableEmbedding decode_inj
  let e : Code ≃ᵐ Config := h.equivRange.trans ((MeasurableEquiv.cast (congrArg (fun s : Set Config => (s : Type)) decode_surj.range_eq) (by rw [decode_surj.range_eq])).trans (MeasurableEquiv.Set.univ Config))
  obtain ⟨t, hb, hpo⟩ := this.polish
  refine ⟨⟨t.induced e.symm, @BorelSpace.mk _ (t.induced e.symm) _ ?_, @Equiv.polishSpace_induced _ _ t hpo e.symm.toEquiv⟩⟩
  rw [borel_comap, ← BorelSpace.measurable_eq (α := Code)]
  exact e.symm.measurableEmbedding.comap_eq.symm



end LJ.Low.Gin
