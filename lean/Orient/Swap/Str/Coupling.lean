import Orient.Swap.Str.Gradient
import Orient.Swap.Transport

/-! Project a competitor on Qₗ to the whitened strip. For the reverse
bound use the full-field midpoint with the *conditioned* ideal as second
input. Its entropy loss is paid once and no gluing of plans is needed. -/
noncomputable section
open Set Orient.Concrete Orient.Couple MeasureTheory Filter
namespace Orient.Swap.Str

variable {V : Finset Lattice} {M : ℝ} {L : Laws V M} {d : ℕ}

private lemma map_plan {J : Measure (Patch × Patch)}
    (h : Joint L.source L.ideal J) {f : Patch → Vec d} (hf : Measurable f) :
    Coupled (L.source.map f) (L.ideal.map f) (J.map (Prod.map f f)) := by
  have hm := hf.prodMap hf
  constructor
  · rw [Measure.map_map measurable_fst hm,← h.left,Measure.map_map hf measurable_fst]
    rfl
  rw [Measure.map_map measurable_snd hm,← h.right,Measure.map_map hf measurable_snd]
  rfl

lemma Joint.restrict {J : Measure (Patch × Patch)} (h : Joint L.source L.ideal J)
    {W : Finset Lattice} (sub : W ⊆ V) :
    minCost W (L.source.map (cut W)) (L.ideal.map (cut W)) ≤ ∫ z, diff V z ∂J := by
  have := L.ps
  have hm := (cut_meas W).prodMap (cut_meas W)
  have hj : Joint (L.source.map (cut W)) (L.ideal.map (cut W))
      (J.map (Prod.map (cut W) (cut W))) := by
    constructor
    · rw [Measure.map_map measurable_fst hm,← h.left,Measure.map_map (cut_meas W) measurable_fst]
      rfl
    rw [Measure.map_map measurable_snd hm,← h.right,Measure.map_map (cut_meas W) measurable_snd]
    rfl
  refine (minCost_le hj).trans ?_
  rw [integral_map hm.aemeasurable (diff_meas W).aestronglyMeasurable]
  have hi := diff_integrable h L.bs L.bi
  refine MeasureTheory.integral_mono (hi.mono_nonneg ((diff_meas W).comp hm).aestronglyMeasurable
    (.of_forall fun _ => diff_nn _ _) (.of_forall fun z => restrict_diff sub z.1 z.2)) hi
    fun z => restrict_diff sub z.1 z.2

lemma monotone_cost {W : Finset Lattice} (sub : W ⊆ V) (L : Laws V M) :
    minCost W (L.source.map (cut W)) (L.ideal.map (cut W)) ≤ L.cost := by
  have := L.ps
  have := L.pi
  exact le_minCost fun _ h => h.restrict sub

/-- `project` includes the linear change of variables that realizes the
strip metric. `meanCost` is evaluated on each marginal separately. -/
structure Slice (L : Laws V M) where
  dim : ℕ
  project : Patch → Vec dim
  meas : Measurable project
  h₀ : ℝ
  h₁ : ℝ
  source : HasEntropy (L.source.map project) h₀
  ideal : HasEntropy (L.ideal.map project) h₁
  multiplier : Vec dim →L[ℝ] Vec dim
  strict : ‖multiplier‖ < 1
  factor : ℝ
  pos : 0 < factor
  meanCost : Patch → ℝ
  bmeas : Measurable meanCost
  bi : Integrable meanCost L.source
  bj : Integrable meanCost L.ideal
  poincare : ∀ u v, ‖project u-project v‖^2 ≤ factor*diff V (u,v) + meanCost u + meanCost v

def Slice.base (S : Slice L) :=
  (∫ x, S.meanCost x ∂L.source) + ∫ x, S.meanCost x ∂L.ideal

lemma competitor (S : Slice L) {J : Measure (Patch × Patch)} (h : Joint L.source L.ideal J) :
    cost (J.map (Prod.map S.project S.project)) ≤
      S.factor*(∫ z, diff V z ∂J) + S.base := by
  have := L.ps
  have hm := S.meas.prodMap S.meas
  have hc := cost_integrable S.source.2.1 S.ideal.2.1 (map_plan h S.meas)
  have sm : Measurable (@sqCost S.dim) := by unfold sqCost; fun_prop
  have ci := (integrable_map_measure sm.aestronglyMeasurable hm.aemeasurable).mp hc
  have a := (diff_integrable h L.bs L.bi).const_mul S.factor
  have b := h.fst.integrable_comp_of_integrable S.bi
  have c := h.snd.integrable_comp_of_integrable S.bj
  have le := MeasureTheory.integral_mono ci ((a.add b).add c) (fun z => S.poincare z.1 z.2)
  rw [integral_add' (a.add b) c,integral_add' a b,integral_const_mul] at le
  have l := integral_map (μ := J) measurable_fst.aemeasurable S.bmeas.aestronglyMeasurable
  have r := integral_map (μ := J) measurable_snd.aemeasurable S.bmeas.aestronglyMeasurable
  rw [h.left] at l
  rw [h.right] at r
  change (∫ z, sqCost z ∂J.map (Prod.map S.project S.project)) ≤ _
  rw [integral_map hm.aemeasurable sm.aestronglyMeasurable,Slice.base,l,r,← add_assoc]
  exact le

structure Plan (S : Slice L) where
  joint : Measure (Vec S.dim × Vec S.dim)
  marginals : Coupled (L.source.map S.project) (L.ideal.map S.project) joint
  plus : ℝ
  minus : ℝ
  hp : HasEntropy (joint.map (mix S.multiplier)) plus
  hm : HasEntropy (joint.map (mix (-S.multiplier))) minus
  entropy : S.h₀ + S.h₁ ≤ plus + minus
  optimal : ∀ J, Coupled (L.source.map S.project) (L.ideal.map S.project) J →
    cost joint ≤ cost J

theorem couple (mt : MidpointTransport) (S : Slice L) : Nonempty (Plan S) := by
  obtain ⟨J,h,opt,⟨x,y,hx,hy,le⟩,_⟩ := mt _ _ _ _ _ S.source S.ideal S.multiplier S.strict
  exact ⟨J,h,x,y,hx,hy,le,opt⟩

theorem Plan.bound {S : Slice L} (J : Plan S) : cost J.joint ≤ S.factor*L.cost + S.base := by
  have := L.ps
  have := L.pi
  rw [← sub_le_iff_le_add,← div_le_iff₀' S.pos]
  refine le_minCost fun K h => (div_le_iff₀' S.pos).mpr (sub_le_iff_le_add.mpr ?_)
  exact (J.optimal _ (map_plan h S.meas)).trans (competitor S h)

variable {c Z : ℝ}

/-- Full-field data in coordinates in which the pin plus Dirichlet form
dominates the gradient cost on the restricted region. `K` includes the
additive constant from the chosen coordinates. -/
structure Reference (L : Laws V M) (c Z : ℝ) where
  dim : ℕ
  read : Vec dim → Patch
  meas : Measurable read
  dominates : ∀ x y, diff V (read x,read y) ≤ ‖x-y‖^2
  support : Set (Vec dim)
  sm : MeasurableSet support
  K : Vec dim → ℝ
  km : Measurable K
  low : ∃ b, ∀ x ∈ support, b ≤ K x
  convex : ∀ x ∈ support, ∀ y ∈ support, let m := interpolate (1/2) (x,y)
    m ∈ support ∧ K m ≤ (K x+K y)/2 - (4*c)/8*‖x-y‖^2
  density : Vec dim → ℝ
  nn : ∀ x, 0 ≤ density x
  norm : (∫ x, density x) = 1
  boltzmann : ∀ x ∈ support, density x = Real.exp (-K x-Z)
  law : Measure (Vec dim)
  entropy : ℝ
  ent : HasEntropy law entropy
  feasible : ∀ᵐ x ∂law, x ∈ support
  integrable : Integrable K law
  marginal : law.map read = L.ideal
  half : Z - Real.log 2 ≤ entropy - ∫ x, K x ∂law

def Reference.value (B : Reference L c Z) := B.entropy - ∫ x, B.K x ∂B.law

structure Complete (B : Reference L c Z) where
  law : Measure (Vec B.dim)
  entropy : ℝ
  ent : HasEntropy law entropy
  feasible : ∀ᵐ x ∂law, x ∈ B.support
  integrable : Integrable B.K law
  marginal : law.map B.read = L.source

def Complete.value {B : Reference L c Z} (O : Complete B) :=
  O.entropy - ∫ x, B.K x ∂O.law

theorem deficit (mt : MidpointTransport) (hc : 0 ≤ c) {B : Reference L c Z}
    (O : Complete B) : c*L.cost ≤ Z-O.value+Real.log 2 := by
  obtain ⟨J,h,_,le⟩ := midpoint_gap mt O.ent B.ent B.sm
    O.feasible B.feasible B.km O.integrable B.integrable B.low B.convex B.half
    (fun _ _ ent supp hi => variational ent supp hi B.nn B.norm B.boltzmann)
  · have hm := B.meas.prodMap B.meas
    have hj : Joint L.source L.ideal (J.map (Prod.map B.read B.read)) := by
      constructor
      · rw [Measure.map_map measurable_fst hm,← O.marginal,← h.1,
          Measure.map_map B.meas measurable_fst]
        rfl
      rw [Measure.map_map measurable_snd hm,← B.marginal,← h.2,
        Measure.map_map B.meas measurable_snd]
      rfl
    have b : L.cost ≤ cost J := by
      refine (minCost_le hj).trans ?_
      rw [integral_map hm.aemeasurable (diff_meas _).aestronglyMeasurable]
      have ci := cost_integrable O.ent.2.1 B.ent.2.1 h
      refine MeasureTheory.integral_mono (ci.mono_nonneg ((diff_meas _).comp hm).aestronglyMeasurable
        (.of_forall fun _ => diff_nn _ _) (.of_forall fun z => B.dominates z.1 z.2)) ci
        fun z => B.dominates z.1 z.2
    refine (mul_le_mul_of_nonneg_left b hc).trans ?_
    unfold Complete.value
    linarith

end Orient.Swap.Str
