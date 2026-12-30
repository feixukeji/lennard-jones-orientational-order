import Orient.Thin.Measurable
import Orient.Thin.Split

/-! The unnormalised joint law of the input and retained configurations. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {k : ℕ} {x : Fin k → Plane} {p : Period}

lemma sites_cf (hx : ∀ i, x i ∈ p.domain) :
    sites p (cf x) = Finset.univ.image x := by
  ext y
  rw [mem_sites, Finset.mem_image]
  exact ⟨fun h => h.1.imp fun _ hi => ⟨Finset.mem_univ _,hi⟩, by
    rintro ⟨i,_,rfl⟩; exact ⟨mem_range_self i,hx i⟩⟩

lemma sites_left (hx : ∀ i, x i ∈ p.domain) (s : Finset (Fin k)) :
    sites p (splitPair s x).1 = s.image x := by
  ext y
  rw [mem_sites,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,rfl⟩,_⟩
    exact ⟨_,i.property,rfl⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨⟨⟨i,hi⟩,rfl⟩,hx i⟩

lemma sites_right (hi : Function.Injective x) (hx : ∀ i, x i ∈ p.domain)
    (s : Finset (Fin k)) :
    sites p (splitPair s x).2 = (Finset.univ.image x) \ s.image x := by
  ext y
  rw [mem_sites,Finset.mem_sdiff,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,rfl⟩,_⟩
    refine ⟨⟨i.val,Finset.mem_univ _,rfl⟩,?_⟩
    rintro ⟨j,hj,he⟩
    exact i.property ((hi he) ▸ hj)
  · rintro ⟨⟨i,_,rfl⟩,h⟩
    exact ⟨⟨⟨i,fun hi => h ⟨i,hi,rfl⟩⟩,rfl⟩,hx i⟩

def chance (η : ℝ) (p : Period) (z : Config × Config) :=
  ENNReal.ofReal (hard η p (sites p z.1) * score η p z.1 z.2)

lemma chance_meas (η : ℝ) (p : Period) : Measurable (chance η p) :=
  ((hard_meas η p measurable_fst).mul
    (score_meas η p measurable_fst measurable_snd)).ennreal_ofReal

lemma chance_sum (η : ℝ) (hi : Function.Injective x) (hx : ∀ i, x i ∈ p.domain) :
    ∑ s : Finset (Fin k), chance η p (splitPair s x) = 1 := by
  let Z := Finset.univ.image x
  have hc : Z.card = k := by simp [Z,Finset.card_image_of_injective _ hi]
  have h : ∑ s : Finset (Fin k), prob η p k (s.image x) (Z \ s.image x) = 1 := by
    have h0 := prob_sum η p Z
    rw [hc] at h0
    unfold Z at *
    rw [Finset.powerset_image,Finset.sum_image (Finset.image_injective hi).injOn,
      Finset.powerset_univ] at h0
    exact h0
  have hd (s : Finset (Fin k)) : (s.image x).card + (Z \ s.image x).card = k := by
    rw [add_comm,Finset.card_sdiff_add_card_eq_card (Finset.image_mono x (Finset.subset_univ s)),hc]
  rw [← ENNReal.ofReal_one,← h,ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun s _ => ?_
    unfold chance score
    rw [sites_left hx,sites_right hi hx,hd]
    rfl
  · exact fun s _ => mul_nonneg (hard_bounds _ _ _).1 (reject_bounds _ _ _ _ _ (hd s)).1

def merge (z : Config × Config) := jn z.1 z.2
def output (z : Config × Config) := (merge z,z.1)
lemma merge_meas : Measurable merge := measurable_jn
lemma output_meas : Measurable output := merge_meas.prodMk measurable_fst

def mass (w : Window) (β μ η : ℝ) (p : Period) (z : Config × Config) :=
  ENNReal.ofReal (p.weight w.m w.n β μ (merge z)) * chance η p z

lemma mass_meas (w : Window) (β μ η : ℝ) (p : Period) : Measurable (mass w β μ η p) :=
  (((p.measurable_weight (by linarith [w.hn] : 2 < w.n) w.hm β μ).comp merge_meas).ennreal_ofReal).mul
    (chance_meas η p)

def joint (w : Window) (β μ η : ℝ) (p : Period) :=
  (((mQ p.domain).prod (mQ p.domain)).withDensity (mass w β μ η p)).map output

lemma joint_integral (w : Window) (β μ η : ℝ) (p : Period)
    {f : Config × Config → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂joint w β μ η p =
      ∫⁻ z, mass w β μ η p z * f (output z) ∂(mQ p.domain).prod (mQ p.domain) := by
  rw [joint,lintegral_map hf output_meas]
  exact lintegral_withDensity_eq_lintegral_mul _ (mass_meas _ _ _ _ _) (hf.comp output_meas)

theorem joint_subset (w : Window) (β μ η : ℝ) (p : Period) :
    ∀ᵐ z ∂joint w β μ η p, z.2.val ⊆ z.1.val := by
  have h : MeasurableSet {z : Config × Config | z.2.val ⊆ z.1.val} := by
    have hm := exists_point (p := fun z : Config × Config => fun x => x ∉ z.1.val)
      measurable_snd (((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        measurableSet_mem).compl
    convert hm.compl using 1
    ext z
    simp [Set.subset_def]
  unfold joint
  apply (ae_map_iff output_meas.aemeasurable h).mpr
  exact Eventually.of_forall fun _ => subset_union_right

theorem joint_fst (w : Window) (β μ η : ℝ) (p : Period) :
    (joint w β μ η p).map Prod.fst = p.raw w.m w.n β μ := by
  have hw := (p.measurable_weight (by linarith [w.hn] : 2 < w.n) w.hm β μ).ennreal_ofReal
  ext B hB
  let f := B.indicator (1 : Config → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one (μ := p.raw w.m w.n β μ) hB,
    lintegral_map hf measurable_fst]
  have mf : Measurable (fun z : Config × Config => f z.1) := hf.comp measurable_fst
  have mg : Measurable (fun z => mass w β μ η p z * f (merge z)) :=
    (mass_meas _ _ _ _ _).mul (hf.comp merge_meas)
  rw [joint_integral _ _ _ _ _ mf,Period.raw,lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_mQ (hw.mul hf)]
  refine (split_integral mg _).trans ?_
  refine tsum_congr fun k => congrArg _ (lintegral_congr_ae ?_)
  apply (ae_restrict_iff' (measurableSet_lb (Fin k) p.measurable_domain)).mpr
  filter_upwards [ae_injective k] with x hi hx
  change (∑ s : Finset (Fin k), mass w β μ η p (splitPair s x) * f (merge (splitPair s x))) =
    ENNReal.ofReal (p.weight w.m w.n β μ (cf x)) * f (cf x)
  simp only [mass,merge,split_join,← Finset.sum_mul,← Finset.mul_sum,chance_sum η hi (mem_lb.mp hx),
    mul_one]

end Orient.Thin
