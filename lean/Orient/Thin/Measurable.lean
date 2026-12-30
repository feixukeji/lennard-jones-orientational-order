import Orient.Thin.Priority

/-! Measurable processing of unordered finite configurations. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {α : Type} [MeasurableSpace α] {S T : α → Config} {u : α → Plane}

lemma edge_meas (η : ℝ) (p : Period) {v : α → Plane} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => edge η p (u a) (v a) := by
  have m : Measurable stepFn := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.div measurable_id).exp measurable_const
  have m' : Measurable step01 :=
    m.div (m.add (m.comp (measurable_const.sub measurable_id)))
  have md : Measurable fun a => sepDist (some p) (u a) (v a) :=
    Measurable.iInf fun _ => ((hu.sub hv).add_const _).norm
  exact m'.comp ((md.sub_const η).div_const η)

lemma erase_meas (hS : Measurable S) (hu : Measurable u) :
    Measurable fun a => (S a).out {u a} := by
  apply Config.measurable_of_meas
  intro B hB
  simp_rw [Config.meas_out _ (measurableSet_singleton _),Measure.restrict_apply hB]
  exact Config.measurable_meas_set hS (B := fun a => B ∩ {u a}ᶜ)
    ((measurable_snd hB).inter (measurableSet_eq_fun measurable_snd (hu.comp measurable_fst)).compl)

lemma sites_out (p : Period) (S : Config) (x : Plane) :
    sites p (S.out {x}) = (sites p S).erase x := by
  ext y
  rw [Finset.mem_erase,mem_sites,mem_sites]
  simp only [Config.out,Set.mem_sdiff,mem_singleton_iff,ne_eq]
  tauto

lemma sites_card (p : Period) (hS : Measurable S) : Measurable fun a => (sites p (S a)).card := by
  have h := (Measure.measurable_coe MeasurableSet.univ).comp
    (Config.measurable_meas.comp (p.measurable_base.comp hS))
  apply measurable_to_countable'
  intro k
  convert h (measurableSet_singleton (k : ℝ≥0∞)) using 1
  ext a
  simp only [mem_preimage,Function.comp_apply,mem_singleton_iff,p.all_count,
    Nat.cast_inj,sites,Set.ncard_eq_toFinset_card _ (p.central_finite _)]

lemma sites_sum (p : Period) (hS : Measurable S) {f : α → Plane → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => ∑ x ∈ sites p (S a), f a x := by
  have e (a) : (∑ x ∈ sites p (S a), f a x) =
      ∑' x : (p.base (S a)).val, f a x.val := by
    let _ := (p.central_finite (S a)).fintype
    change _ = ∑' x : p.central (S a), f a x.val
    rw [tsum_fintype]
    exact Finset.sum_subtype _ (fun x => mem_sites) _
  simp_rw [e]
  exact measurable_tsum_conf (p.measurable_base.comp hS) hf

lemma sites_prod (p : Period) (hS : Measurable S) {f : α → Plane → ℝ}
    (hf : Measurable (Function.uncurry f)) (hn : ∀ a x, 0 ≤ f a x) :
    Measurable fun a => ∏ x ∈ sites p (S a), f a x := by
  let E := {a | ∃ x ∈ (p.base (S a)).val, f a x = 0}
  have hE : MeasurableSet E := exists_point (p.measurable_base.comp hS)
    (measurableSet_eq_fun hf measurable_const)
  have e : (fun a => ∏ x ∈ sites p (S a), f a x) = Eᶜ.indicator
      (fun a => Real.exp (∑ x ∈ sites p (S a), Real.log (f a x))) := by
    funext a
    by_cases ha : a ∈ E
    · rw [indicator_of_notMem (not_not.mpr ha)]
      obtain ⟨x,hx,he⟩ := ha
      exact Finset.prod_eq_zero (mem_sites.mpr hx) he
    · rw [indicator_of_mem ha,Real.exp_sum]
      refine Finset.prod_congr rfl fun x hx => ?_
      exact (Real.exp_log ((hn a x).lt_of_ne (Ne.symm fun h =>
        ha ⟨x,mem_sites.mp hx,h⟩))).symm
  rw [e]
  exact (sites_sum p hS (f := fun a x => Real.log (f a x)) (Real.measurable_log.comp hf)).exp.indicator
    hE.compl

lemma accept_meas (η : ℝ) (p : Period) (hS : Measurable S) (hu : Measurable u) :
    Measurable fun a => accept η p (sites p (S a)) (u a) :=
  sites_prod p hS (f := fun a x => edge η p (u a) x)
    (edge_meas η p (hu.comp measurable_fst) measurable_snd) fun _ _ => (step_bounds _).1

lemma hard_meas (η : ℝ) (p : Period) (hS : Measurable S) :
    Measurable fun a => hard η p (sites p (S a)) := by
  unfold hard
  apply Measurable.sqrt
  refine sites_prod p hS (f := fun a x => accept η p ((sites p (S a)).erase x) x)
    ?_ fun _ _ => (accept_bounds _ _ _ _).1
  simp only [← sites_out]
  exact accept_meas η p (erase_meas (hS.comp measurable_fst) measurable_snd) measurable_snd

lemma reject_meas (η : ℝ) (p : Period) (hS : Measurable S) (hT : Measurable T) (k : ℕ) :
    Measurable fun a => reject η p k (sites p (S a)) (sites p (T a)) := by
  induction k generalizing α with
  | zero => simp only [reject]; exact measurable_const
  | succ k ih =>
    simp only [reject]
    refine Measurable.div_const (Measurable.add (sites_sum p hS ?_) (sites_sum p hT ?_)) _
    · simp only [← sites_out]
      exact ih (erase_meas (hS.comp measurable_fst) measurable_snd) (hT.comp measurable_fst)
    · simp only [← sites_out]
      exact (measurable_const.sub (accept_meas η p (hS.comp measurable_fst) measurable_snd)).mul
        (ih (hS.comp measurable_fst) (erase_meas (hT.comp measurable_fst) measurable_snd))

def score (η : ℝ) (p : Period) (S T : Config) :=
  reject η p ((sites p S).card + (sites p T).card) (sites p S) (sites p T)

lemma score_meas (η : ℝ) (p : Period) (hS : Measurable S) (hT : Measurable T) :
    Measurable fun a => score η p (S a) (T a) := by
  have h : Measurable fun q : α × ℕ =>
      reject η p q.2 (sites p (S q.1)) (sites p (T q.1)) :=
    measurable_from_prod_countable_left fun k => reject_meas η p hS hT k
  exact h.comp (measurable_id.prodMk ((sites_card p hS).add (sites_card p hT)))

end Orient.Thin
