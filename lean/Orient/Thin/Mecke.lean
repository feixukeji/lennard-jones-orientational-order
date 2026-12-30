import Orient.Thin.Ruelle

/-! A one-point insertion bound for the unnormalised Poisson integral. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

private def onlyOne (p : Period) (g : Plane → Config → ℝ≥0∞) (z : Config × Config) :=
  if size p z.1 = 1 then ∫⁻ y, g y z.2 ∂z.1.meas else 0

variable {p : Period} {g : Plane → Config → ℝ≥0∞}

private lemma onlyOne_meas (p : Period) (hg : Measurable (Function.uncurry g)) :
    Measurable (onlyOne p g) := by
  refine Measurable.ite (measurableSet_eq_fun (sites_card p measurable_fst) measurable_const)
    (Config.measurable_lintegral measurable_fst (f := fun z y => g y z.2) ?_) measurable_const
  exact hg.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

private lemma onlyOne_int (p : Period) (hg : Measurable (Function.uncurry g)) (T : Config) :
    (∫⁻ S, onlyOne p g (S,T) ∂mQ p.domain) = ∫⁻ y in p.domain, g y T := by
  have hm : Measurable fun S => onlyOne p g (S,T) :=
    (onlyOne_meas p hg).comp (measurable_id.prodMk measurable_const)
  have size_cf {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x)
      (hx : x ∈ lb (Fin N) p.domain) : size p (cf x) = N := by
    rw [size,sites_cf (mem_lb.mp hx),Finset.card_image_of_injective _ hi,Finset.card_univ,
      Fintype.card_fin]
  rw [lintegral_mQ hm,tsum_eq_single 1]
  · simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_mul,lI]
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Plane)
    have hd : lb (Fin 1) p.domain = e ⁻¹' p.domain := by
      ext x
      rw [mem_lb]
      exact ⟨fun h => h default,fun h i => by rw [Subsingleton.elim i default]; exact h⟩
    have he := (volume_preserving_piUnique (fun _ : Fin 1 => Plane)).setLIntegral_comp_preimage_emb
      e.measurableEmbedding (fun y => g y T) p.domain
    rw [← he]
    change _ = ∫⁻ x in e ⁻¹' p.domain, g (e x) T
    rw [← hd]
    refine lintegral_congr_ae ?_
    apply (ae_restrict_iff' (measurableSet_lb _ p.measurable_domain)).mpr
    filter_upwards [ae_injective 1] with x hi hx
    rw [onlyOne,ite_eq_left (size_cf hi hx),lintegral_cf hi,Fin.sum_univ_one]
    rfl
  · intro N hN
    have he : lI (Fin N) p.domain (fun S => onlyOne p g (S,T)) = 0 := by
      rw [lI,← lintegral_zero (μ := volume.restrict (lb (Fin N) p.domain))]
      refine lintegral_congr_ae ?_
      apply (ae_restrict_iff' (measurableSet_lb _ p.measurable_domain)).mpr
      filter_upwards [ae_injective N] with x hi hx
      exact ite_eq_right (fun h => hN ((size_cf hi hx).symm.trans h))
    rw [he,mul_zero]

private lemma single_split {k : ℕ} {x : Fin k → Plane} (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ p.domain) (i : Fin k) :
    onlyOne p g (splitPair {i} x) =
      g (x i) (conf ((sites p (cf x)).erase (x i))) := by
  have h1 : (splitPair {i} x).1 = sg (x i) := by
    apply Config.ext'
    rw [sg_carrier]
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      exact congrArg x (Finset.mem_singleton.mp j.property)
    · rintro rfl
      exact ⟨⟨i,Finset.mem_singleton_self _⟩,rfl⟩
  have h2 : (splitPair {i} x).2 = conf ((sites p (cf x)).erase (x i)) := by
    have hd : (splitPair {i} x).2.val ⊆ p.domain := by rintro _ ⟨j,rfl⟩; exact hx _
    conv_lhs => rw [← conf_sites hd]
    rw [sites_right hi hx,sites_cf hx,Finset.image_singleton,Finset.sdiff_singleton_eq_erase]
  have h3 : size p (splitPair {i} x).1 = 1 := by rw [size,sites_left hx]; simp
  rw [onlyOne,ite_eq_left h3,h1,h2,sg,lintegral_cf (fun _ _ _ => Subsingleton.elim _ _),
    Fin.sum_univ_one]

theorem mecke_le {F : Config → ℝ≥0∞} (mF : Measurable F) (mg : Measurable (Function.uncurry g))
    (X : Sites) (h : ∀ Y : Sites, Admissible p X Y →
      F (conf Y) ≤ ∑ y ∈ Y, g y (conf (Y.erase y))) :
    (∫⁻ S, F S ∂mQ p.domain) ≤ ∫⁻ y in p.domain, ∫⁻ S, g y S ∂mQ p.domain := by
  have e : (∫⁻ z, onlyOne p g z ∂(mQ p.domain).prod (mQ p.domain)) =
      ∫⁻ y in p.domain, ∫⁻ S, g y S ∂mQ p.domain := by
    rw [lintegral_prod_symm _ (onlyOne_meas _ mg).aemeasurable]
    simp_rw [onlyOne_int p mg]
    exact (lintegral_lintegral_swap mg.aemeasurable).symm
  rw [← e,split_integral (onlyOne_meas _ mg),lintegral_mQ mF]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right (lintegral_mono_ae ?_) _
  rw [ae_restrict_iff' (measurableSet_lb _ p.measurable_domain)]
  filter_upwards [ae_injective k,avoid X k] with x hi ha hx
  have hd := mem_lb.mp hx
  have hs : Admissible p X (sites p (cf x)) := by
    refine ⟨fun _ h => (mem_sites.mp h).2,Finset.disjoint_left.mpr ?_⟩
    intro y hy h'
    obtain ⟨i,rfl⟩ := (mem_sites.mp h').1
    exact ha i hy
  have h1 := h _ hs
  rw [conf_sites (S := cf x) (range_subset_iff.mpr hd)] at h1
  refine h1.trans ?_
  have h2 : (∑ y ∈ sites p (cf x), g y (conf ((sites p (cf x)).erase y))) =
      ∑ i, onlyOne p g (splitPair {i} x) := by
    simp_rw [single_split hi hd]
    rw [sites_cf hd,Finset.sum_image hi.injOn]
  rw [h2]
  let f : Finset (Fin k) → ℝ≥0∞ := fun s => onlyOne p g (splitPair s x)
  have hinj : Function.Injective (fun i : Fin k => ({i} : Finset (Fin k))) := by
    intro i j he; simpa using he
  have e' := Finset.sum_image (f := f) (s := Finset.univ) hinj.injOn
  exact e'.ge.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => zero_le)

end Orient.Thin
