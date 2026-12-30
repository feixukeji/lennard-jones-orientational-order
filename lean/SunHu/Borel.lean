import SunHu.Subregion

/-! Gibbs equations on *all* bounded Borel regions as in §1.1. -/
open LJ LJ.Local LJ.LowStatement SunHu.Cutoff SunHu.Unordered MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Spec
variable {p : Powers} {β μ : ℝ} {P : Measure Config} {W U V : Window}

theorem Division.consistency (d : Division W U V) (hb : 0 < β) (μ : ℝ)
    {X : Config} (dec : Decays p X) {A : Set Config} (m : MeasurableSet A) :
    ∫⁻ Y, kernel p β μ V.carrier Y A ∂kernel p β μ W.carrier X =
      kernel p β μ W.carrier X A := by
  let ξ := X.out W.carrier
  let g := fun Y => kernel p β μ V.carrier Y A
  let t := fun Y => factor p β μ W Y
  have e : ∀ z ∈ ξ.1, z ∉ W.carrier := fun _ b => b.2
  have mg : Measurable g := (Measure.measurable_coe m).comp (kernel_meas p β μ _ V.borel)
  have ht : Measurable t := factor_meas _ _ _ _
  let q := A.indicator (1 : Config → ℝ≥0∞)
  have mq : Measurable q := measurable_one.indicator m
  have h : base W.carrier ξ (fun Y => t Y*g Y) = base W.carrier ξ (fun Y => t Y*q Y) := by
    rw [split_base U.borel V.borel d.union d.disjoint ξ (f:=fun Y => t Y*g Y) (ht.mul mg),
      split_base U.borel V.borel d.union d.disjoint ξ (f:=fun Y => t Y*q Y) (ht.mul mq)]
    apply tsum_congr
    intro k
    congr 1
    apply setLIntegral_congr_fun (region_meas U.borel k)
    intro x hx
    have dis : ∀ z ∈ (ξ.add x).1, z ∉ V.carrier := by
      rintro z (⟨i,rfl⟩|c) zV
      · exact Set.disjoint_left.mp d.disjoint (hx i (Set.mem_univ i)) zV
      · exact e z c (d.union.symm ▸ Or.inr zV)
    exact inside_integral d (add_decays (dout dec _) _) hb μ dis m
  have a := congrArg (vac W.carrier * ·) h
  unfold t at a
  rw [base_factor p β μ W mg e,base_factor p β μ W mq e] at a
  unfold q at a
  rw [lintegral_indicator_one m] at a
  change (∫⁻ Y, g Y ∂kernel p β μ W.carrier X) = _
  unfold kernel
  rw [lintegral_smul_measure,Measure.smul_apply,a]

theorem resample (g : GibbsState p.m p.n β μ P) (s : Stationary P) (hb : 0 < β)
    (V : Window) : P = P.bind (kernel p β μ V.carrier) := by
  let := g.prob
  obtain ⟨z,L,hL,i⟩ := square_enclosure V
  have b : Local.square z L ⊆ Metric.closedBall (0:Plane) (2*L + ‖z‖) :=
    fun x e => mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add x z).trans
      (add_le_add_left (mem_closedBall_iff_norm.mp (square_subset_ball z L e)) _))
  let W : Window := ⟨_,measurableSet_square z L,_,b⟩
  let U : Window := ⟨W.carrier \ V.carrier,W.borel.diff V.borel,W.bound,
    Set.sdiff_subset.trans W.bounded⟩
  have d : Division W U V := by
    constructor
    · exact (Set.sdiff_union_of_subset i).symm
    · exact Set.disjoint_left.mpr fun _ h t => h.2 t
  ext A m
  let f := fun X => kernel p β μ V.carrier X A
  have mf : Measurable f := (Measure.measurable_coe m).comp (kernel_meas _ _ _ _ V.borel)
  have eq (F : Config → ℝ≥0∞) (h : Measurable F) :
      ∫⁻ X, F X ∂P = ∫⁻ X, ∫⁻ Y, F Y ∂kernel p β μ W.carrier X ∂P := by
    rw [←Measure.lintegral_bind (kernel_meas p β μ W.carrier W.borel).aemeasurable
      h.aemeasurable,integrated _ _ _ W.carrier W.borel P h]
    exact g.dlr _ _ hL F h
  rw [Measure.bind_apply m (kernel_meas _ _ _ _ V.borel).aemeasurable,
    ←lintegral_indicator_one m,eq _ (measurable_one.indicator m),eq f mf]
  apply lintegral_congr_ae
  filter_upwards [root_decay g s hb] with X dec
  rw [lintegral_indicator_one m]
  exact (d.consistency hb μ dec m).symm

def BorelDLR (p : Powers) (β μ : ℝ) (P : Measure Config) :=
  IsProbabilityMeasure P ∧ ∀ D : Set Plane, MeasurableSet D → Bornology.IsBounded D →
    ∀ f : Config → ℝ≥0∞, Measurable f →
    (∫⁻ X, f X ∂P) = ∫⁻ X, (partOut p.m p.n β μ D (X.out D))⁻¹ *
      poissonInt D (fun _ x => LowStatement.boltz p.m p.n β μ (X.out D) x *
        f ((X.out D).add x)) ∂P

theorem bounded_dlr (g : GibbsState p.m p.n β μ P) (s : Stationary P) (hb : 0 < β) :
    BorelDLR p β μ P := by
  refine ⟨g.prob,?_⟩
  intro D m b f h
  obtain ⟨r,e⟩ := b.subset_closedBall 0
  let W : Window := ⟨D,m,r,e⟩
  exact (congrArg (fun Q => ∫⁻ X, f X ∂Q) (resample g s hb W)).trans
    (integrated p β μ D m P h)

end SunHu.Spec

