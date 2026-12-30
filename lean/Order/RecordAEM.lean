import Order.ConvexExtension
import Orient.Rec.Fibre.Probes

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned

theorem record_meas {r : Run} {j : ℕ} {p : Period} {b : Record} {Q : Measure b.Space}
    (he : 0 < r.a.η) (hL : r.a.η ≤ p.L) (hp : r.a.minL j ≤ p.L)
    (inp : r.Input j)
    (h : ∀ᵐ x ∂Q, separated p r.a.η (b.placed p x) ∧
      (b.placed p x).card = b.fixed+b.free) :
    AEStronglyMeasurable (fun x => r.smooth j p (b.placed p x)) Q := by
  have coord (i : b.Label) : Continuous (fun x : b.Space => b.pos x i) := by
    cases i with
    | inl i => exact continuous_const
    | inr i => exact continuous_apply i
  let E (x : b.Space) :=
    (∑ i : b.Label, ∑ k : b.Label, Swap.potential r.a.w p (b.pos x i) (b.pos x k))/2
  have measE : Measurable E := by
    have pot : Measurable (Gen.V r.a.w.m r.a.w.n) := by unfold Gen.V; fun_prop
    unfold E
    apply Measurable.div_const
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun k _ => ?_
    unfold Swap.potential
    exact Measurable.tsum fun v =>
      pot.comp (((coord k).measurable.add_const (p.shift v)).sub (coord i).measurable).norm
  have unwrapped (z u : Plane) :
      Swap.potential r.a.w p (p.wrap z) (p.wrap u) = Swap.potential r.a.w p z u := by
    obtain ⟨v,hv⟩ := (p.wrap_spec z).2
    obtain ⟨w,hw⟩ := (p.wrap_spec u).2
    rw [← sub_eq_iff_eq_add.mpr hv,← sub_eq_iff_eq_add.mpr hw]
    exact Swap.potential_shift r.a.w p z u v w
  let D := {x : b.Space | ∀ i k : b.Label, i ≠ k → r.a.η < sepDist p (b.pos x i) (b.pos x k)}
  have measD : MeasurableSet D := by
    simp only [D,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => measurableSet_lt measurable_const
        (Rec.Fibre.sepM p (coord i).measurable (coord k).measurable)
  let e : Fin (b.fixed+b.free) ≃ b.Label := finSumFinEquiv.symm
  let X (x : b.Space) := b.pos x ∘ e
  let C (x : b.Space) := sector p (r.U j) (fun _ => ∅) (X x) univ
  have corr (x : b.Space) : C x = r.U j p (b.placed p x) := by
    have onto : univ.image e = univ := eq_univ_of_forall fun i =>
      mem_image.mpr ⟨e.symm i,mem_univ _,e.apply_symm_apply _⟩
    rw [vertices_eq,← onto,image_image]
    rfl
  have cont : ContinuousOn C D := by
    have cx : Continuous X := continuous_pi fun i => coord (e i)
    intro x hx
    have reg := (inp.1 j le_rfl).1.2.2 p (by intro a eq; cases eq; exact hp)
      _ (X x) (fun _ => ∅) (fun i k ne => hx _ _ (e.injective.ne ne))
    exact (reg.continuousAt.comp (cx.continuousAt (x := x))).continuousWithinAt
  have measC : Measurable (D.indicator C) := by
    rw [← Set.piecewise_eq_indicator]
    exact cont.measurable_piecewise continuous_zero.continuousOn measD
  have meas : Measurable (fun x => -r.a.β * E x + D.indicator C x) :=
    (measE.const_mul _).add measC
  refine meas.aestronglyMeasurable.congr ?_
  filter_upwards [h] with x hx
  obtain ⟨sep,card⟩ := hx
  have mem : x ∈ D := fun i k ne =>
    Record.apart_of_card card sep i (mem_univ _) k (mem_univ _) ne
  have central : ∀ z ∈ b.placed p x, z.1 ∈ p.domain := by
    rw [vertices_eq]
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (p.wrap_spec (b.pos x i)).1
  have energy : p.energy r.a.w.m r.a.w.n (points (b.placed p x)) = E x := by
    unfold E
    rw [Swap.period_energy r.a.w he sep hL central,one_div,← div_eq_inv_mul,
      vertices_eq,sum_image (labels_injective card).injOn]
    apply congrArg (fun z : ℝ => z/2)
    refine sum_congr rfl fun i _ => ?_
    rw [Swap.row,sum_image (labels_injective card).injOn]
    exact sum_congr rfl fun k _ => unwrapped (b.pos x i) (b.pos x k)
  rw [Set.indicator_of_mem mem,corr,Run.smooth,energy]

end Orient.Vib.Pinned
