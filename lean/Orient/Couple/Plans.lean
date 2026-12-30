import Orient.External
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak compactness of plans with fixed marginals. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Orient.Couple
variable {d e : ℕ} {P : Measure (Vec d)} {Q : Measure (Vec e)}

def plans (P : Measure (Vec d)) (Q : Measure (Vec e)) :=
  {J : ProbabilityMeasure (Vec d × Vec e) | Coupled P Q J}

lemma plans_nonempty (P : Measure (Vec d)) (Q : Measure (Vec e))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : (plans P Q).Nonempty := by
  refine ⟨⟨P.prod Q, inferInstance⟩, ?_⟩
  change Coupled P Q (P.prod Q)
  simp [Coupled]

lemma plans_compact (P : Measure (Vec d)) (Q : Measure (Vec e))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : IsCompact (plans P Q) := by
  have hcl : IsClosed (plans P Q) := by
    let p : ProbabilityMeasure (Vec d) := ⟨P, inferInstance⟩
    let q : ProbabilityMeasure (Vec e) := ⟨Q, inferInstance⟩
    have he : plans P Q =
        {J : ProbabilityMeasure (Vec d × Vec e) | J.map Prod.fst = p} ∩
        {J | J.map Prod.snd = q} := by
      ext J
      change _ ↔ J.map Prod.fst = p ∧ J.map Prod.snd = q
      simp only [← ProbabilityMeasure.toMeasure_injective.eq_iff]
      simp [plans, Coupled, p, q, ProbabilityMeasure.toMeasure_map]
    rw [he]
    exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
      (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)
  rw [← hcl.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply (isTightMeasureSet_singleton (μ := P)).subset
    rintro _ ⟨_, ⟨J,hJ,rfl⟩, rfl⟩
    exact hJ.1
  · apply (isTightMeasureSet_singleton (μ := Q)).subset
    rintro _ ⟨_, ⟨J,hJ,rfl⟩, rfl⟩
    exact hJ.2

lemma prob_of_coupled [IsProbabilityMeasure P] {J : Measure (Vec d × Vec e)}
    (h : Coupled P Q J) : IsProbabilityMeasure J := by
  constructor
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
    (show J.map Prod.fst univ = 1 by rw [h.1, measure_univ])

lemma fst_mp {J : Measure (Vec d × Vec e)} (h : Coupled P Q J) :
    MeasurePreserving Prod.fst J P := ⟨measurable_fst, h.1⟩

lemma snd_mp {J : Measure (Vec d × Vec e)} (h : Coupled P Q J) :
    MeasurePreserving Prod.snd J Q := ⟨measurable_snd, h.2⟩

private theorem eventually_lower {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] {f : X → ℝ} {a : ℝ} {J : ProbabilityMeasure X}
    (hc : Continuous f) (h : ∀ x, 0 ≤ f x) (hi : Integrable f (J : Measure X))
    (ha : a < ∫ x, f x ∂(J : Measure X)) :
    ∀ᶠ L : ProbabilityMeasure X in 𝓝 J,
      Integrable f (L : Measure X) → a < ∫ x, f x ∂(L : Measure X) := by
  let F := fun (n : ℕ) (x : X) => min (f x) n
  have ht : Tendsto (fun n => ∫ x, F n x ∂(J : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(J : Measure X))) := by
    apply tendsto_integral_of_dominated_convergence f
    · exact fun n => (hc.min continuous_const).aestronglyMeasurable
    · exact hi
    · intro n
      exact Eventually.of_forall fun x => by
        simp only [F, Real.norm_eq_abs, abs_of_nonneg (le_min (h x) (Nat.cast_nonneg n))]
        exact min_le_left _ _
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))).mono
        fun _ hx => (min_eq_left hx).symm
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds ha)).exists
  let b := BoundedContinuousFunction.ofNormedAddCommGroup (F n) (hc.min continuous_const)
    (n:ℝ) (fun x => by
      simp only [F, Real.norm_eq_abs, abs_of_nonneg (le_min (h x) (Nat.cast_nonneg n))]
      exact min_le_right _ _)
  have hb := ProbabilityMeasure.continuous_integral_boundedContinuousFunction b
  filter_upwards [(hb.tendsto J).eventually (lt_mem_nhds hn)] with L hL hiL
  have hib : Integrable b (L : Measure X) := b.integrable (L : Measure X)
  exact lt_of_lt_of_le hL (integral_mono hib hiL fun _ => min_le_left _ _)

def Controlled (P : Measure (Vec d)) (Q : Measure (Vec e)) (f : Vec d × Vec e → ℝ) :=
  Continuous f ∧ ∃ g h, Continuous g ∧ Continuous h ∧ Integrable g P ∧ Integrable h Q ∧
    ∀ z : Vec d × Vec e, |f z| ≤ g z.1 + h z.2

variable {f : Vec d × Vec e → ℝ}

lemma Controlled.integrable (hf : Controlled P Q f)
    {J : Measure (Vec d × Vec e)} (hj : Coupled P Q J) : Integrable f J := by
  obtain ⟨hc,g,h,_,_,hg,hh,hle⟩ := hf
  exact (((fst_mp hj).integrable_comp_of_integrable hg).add
    ((snd_mp hj).integrable_comp_of_integrable hh)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hle z)

lemma Controlled.neg (hf : Controlled P Q f) : Controlled P Q (fun z => -f z) := by
  obtain ⟨hc,g,h,cg,ch,hg,hh,hle⟩ := hf
  exact ⟨hc.neg,g,h,cg,ch,hg,hh,fun z => by rw [abs_neg]; exact hle z⟩

private lemma Controlled.lower (hf : Controlled P Q f)
    {J : ProbabilityMeasure (Vec d × Vec e)} (hj : J ∈ plans P Q)
    {a : ℝ} (ha : a < ∫ z, f z ∂(J : Measure _)) :
    ∀ᶠ L : ProbabilityMeasure (Vec d × Vec e) in 𝓝[plans P Q] J,
      a < ∫ z, f z ∂(L : Measure _) := by
  obtain ⟨hc,g,h,cg,ch,hg,hh,hle⟩ := hf
  let F := fun z : Vec d × Vec e => g z.1 + h z.2 + f z
  let m := (∫ x, g x ∂P) + (∫ y, h y ∂Q)
  have hi (L : Measure (Vec d × Vec e)) (hl : Coupled P Q L) :
      Integrable F L ∧ (∫ z, F z ∂L) = m + ∫ z, f z ∂L := by
    have hi₁ : Integrable (fun z => g z.1) L := (fst_mp hl).integrable_comp_of_integrable hg
    have hi₂ : Integrable (fun z => h z.2) L := (snd_mp hl).integrable_comp_of_integrable hh
    have hi₃ := Controlled.integrable ⟨hc,g,h,cg,ch,hg,hh,hle⟩ hl
    have hi₄ : Integrable (fun z => g z.1 + h z.2) L := hi₁.add hi₂
    refine ⟨hi₄.add hi₃, ?_⟩
    unfold F m
    rw [integral_add hi₄ hi₃, integral_add hi₁ hi₂,
      ← integral_map measurable_fst.aemeasurable cg.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable ch.aestronglyMeasurable, hl.1, hl.2]
  have ht := eventually_lower (f := F) (by unfold F; fun_prop)
    (fun z => neg_le_iff_add_nonneg.mp (neg_le_abs (f z) |>.trans (hle z)))
    (hi _ hj).1 (a := m + a) (by rw [(hi _ hj).2]; gcongr)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with L hL hl
  have hx := hL (hi _ hl).1
  rw [(hi _ hl).2] at hx
  exact lt_of_add_lt_add_left hx

theorem Controlled.continuous (hf : Controlled P Q f) :
    ContinuousOn (fun J : ProbabilityMeasure (Vec d × Vec e) =>
      ∫ z, f z ∂(J : Measure _)) (plans P Q) := by
  intro J hj
  apply tendsto_order.mpr
  refine ⟨fun _ ha => hf.lower hj ha, ?_⟩
  intro b hb
  simpa only [integral_neg, neg_lt_neg_iff] using hf.neg.lower hj
    (a := -b) (by rw [integral_neg]; exact neg_lt_neg hb)

lemma controlled_diff {f g : Vec d → ℝ} {u v : Vec e → ℝ}
    (cf : Continuous f) (cg : Continuous g) (cu : Continuous u) (cv : Continuous v)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hu : MemLp u 2 Q) (hv : MemLp v 2 Q) :
    Controlled P Q (fun z => (f z.1 - u z.2) * (g z.1 - v z.2)) := by
  refine ⟨by fun_prop, fun x => f x ^ 2 + g x ^ 2, fun y => u y ^ 2 + v y ^ 2,
    by fun_prop, by fun_prop, hf.integrable_sq.add hg.integrable_sq,
    hu.integrable_sq.add hv.integrable_sq, fun ⟨x,y⟩ => ?_⟩
  dsimp only
  apply abs_le.mpr
  constructor <;> nlinarith only [sq_nonneg (f x + u y), sq_nonneg (g x + v y),
    sq_nonneg ((f x - u y) + (g x - v y)), sq_nonneg ((f x - u y) - (g x - v y))]

lemma optimal_plan {R : Measure (Vec d)} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hp : MemLp id 2 P) (hr : MemLp id 2 R) :
    ∃ J, Coupled P R J ∧ ∀ J', Coupled P R J' → cost J ≤ cost J' := by
  have hc : Controlled P R (fun z => ‖z.1 - z.2‖^2) := by
    refine ⟨by fun_prop, fun x => 2 * ‖x‖^2, fun y => 2 * ‖y‖^2, by fun_prop, by fun_prop,
      hp.norm.integrable_sq.const_mul _, hr.norm.integrable_sq.const_mul _, fun ⟨x,y⟩ => ?_⟩
    dsimp only
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_sub_le x y, norm_nonneg (x-y), sq_nonneg (‖x‖ - ‖y‖)]
  obtain ⟨J,hj,hm⟩ := (plans_compact P R).exists_isMinOn (plans_nonempty P R) hc.continuous
  exact ⟨J, hj, fun L hl => hm (a := ⟨L,prob_of_coupled hl⟩) hl⟩

end Orient.Couple
