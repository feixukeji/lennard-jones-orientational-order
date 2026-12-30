import Orient.Thin.Partition

/-! Properties of the explicit priority thinning independent of the
smoothness and decay estimates for derivatives. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable (w : Window) (β μ η : ℝ) (p : Period)

lemma sites_empty : sites p emp = ∅ := by
  ext x; rw [mem_sites]; simp [emp]

lemma part_empty : part w β μ η p emp = 1 := by
  have e (N : ℕ) : lI (Fin N.succ) p.domain (integrand w β μ η p emp) = 0 := by
    rw [lI]
    refine le_zero_iff.mp ?_
    rw [← lintegral_zero (μ := volume.restrict (lb (Fin N.succ) p.domain))]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' (measurableSet_lb _ p.measurable_domain)]
    filter_upwards [ae_injective N.succ] with x hi hx
    have hh : score η p emp (cf x) = 0 := by
      rw [score,sites_empty,sites_cf (mem_lb.mp hx),Finset.card_empty,zero_add,
        Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin,reject]
      simp [accept]
    simp [integrand,hh]
  rw [part,lintegral_mQ (integrand_meas _ _ _ _ _ _),tsum_eq_single 0 (by
    rintro (_|i) h
    · contradiction
    · rw [e,mul_zero])]
  have hcf : ∀ x : Fin 0 → Plane, cf x = emp := fun x => Config.ext' (range_eq_empty x)
  simp only [lI,hcf,setLIntegral_const,lb,volume_pi_pi,integrand,jn_emp,
    p.weight_empty,score,sites_empty]
  simp [reject]

lemma correction_empty (V : Config → ℝ) (hV : V emp = 0) (q : Option Period) :
    correction w β μ η V q ∅ = 0 := by
  have e : points ∅ = emp := Config.ext' (by simp [points,emp])
  cases q <;> simp [correction,e,hV,part_empty]

lemma separated_iff {X : Sites} (hη : 0 < η) :
    separated (some p) η (X.image (fun a => (a,(∅ : Bits)))) ↔ hard η p X ≠ 0 := by
  constructor
  · intro h
    apply ne_of_gt
    apply hard_pos hη
    intro x hx y hy he
    exact h (x,∅) (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (y,∅) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
      (fun e => he (congrArg Prod.fst e))
  · intro h a ha b hb he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact hard_sep hη h x hx y hy fun e => he (by rw [e])

lemma thinned_separated (U : Correction) (hη : 0 < η) :
    ∀ᵐ S ∂thinned w β μ η p U, separated (some p) η (plain S p) := by
  have he (S) : separated (some p) η (plain S p) ↔ hard η p (sites p S) ≠ 0 :=
    separated_iff _ _ hη
  have hm : MeasurableSet {S | ¬ separated (some p) η (plain S p)} := by
    simp only [he,ne_eq,not_not]
    exact measurableSet_eq_fun (hard_meas η p measurable_id) measurable_const
  rw [ae_iff,thinned,withDensity_apply _ hm]
  refine le_zero_iff.mp ?_
  rw [← lintegral_zero (μ := (mQ p.domain).restrict {S | ¬ separated (some p) η (plain S p)})]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hm] with S hS
  have hh : hard η p (sites p S) = 0 := not_ne_iff.mp (mt (he S).mpr hS)
  rw [hard_plain,hh,mul_zero,ENNReal.ofReal_zero]

theorem coupling (hr : Repels w η) (hp : 4 < p.L) (hb : 1 ≤ β)
    (hμ : μ ≤ w.hi) (hη : 0 < η) (hη' : η ≤ 1) (V : Config → ℝ) :
    let J := joint w β μ η p
    J.map Prod.fst = p.raw w.m w.n β μ ∧
    J.map Prod.snd = thinned w β μ η p (correction w β μ η V) ∧
    (∀ᵐ z ∂J, z.2.val ⊆ z.1.val) ∧
    (∀ᵐ z ∂J, separated (some p) η (plain z.2 p)) ∧
    (∫⁻ z, z.1.meas p.domain - z.2.meas p.domain ∂J) ≤
      ENNReal.ofReal (p.area * Real.exp (-β)) * J univ := by
  have hs := joint_snd w β μ η p V hp (by linarith)
  refine ⟨joint_fst _ _ _ _ _,hs,joint_subset _ _ _ _ _,?_,
    mean_deleted w hr hp hb hμ hη hη'⟩
  have hm : MeasurableSet {S | separated (some p) η (plain S p)} := by
    have e (S) : separated (some p) η (plain S p) ↔ hard η p (sites p S) ≠ 0 :=
      separated_iff _ _ hη
    simp only [e]
    exact (measurableSet_eq_fun (hard_meas η p measurable_id) measurable_const).compl
  apply (ae_map_iff measurable_snd.aemeasurable hm).mp
  rw [hs]
  exact thinned_separated _ _ _ _ _ _ hη

end Orient.Thin
