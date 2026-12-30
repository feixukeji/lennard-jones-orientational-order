import Order.ActionAverageIntegral

/-! Change labels and rebase both parts of a moving cloud. The same
neighbourhood works for every value of the integration variable. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Action.Average
open Swap.Jet Concrete

variable {α : Type} {r : Run} {j : ℕ} {p : Period} {C D X : Cloud}
  {F : Cloud → Cloud → Patch → α → ℝ} {K : ℝ} {u : Map}

lemma motion_reads (f : r.labels j C) (x : α) :
    Reads ((C ∪ D).image Prod.fst) (motion r j p F C D f.val x) := by
  intro u v h
  have e (b) (m : b ∈ C ∪ D) : u b.1 = v b.1 := h _ (Finset.mem_image_of_mem _ m)
  have move (Y) (sub : Y ⊆ C ∪ D) : Run.move p u Y = Run.move p v Y :=
    Finset.image_congr fun b hb => Prod.ext (congrArg p.wrap (e b (sub hb))) rfl
  have lab : relabel r j p f.val u = relabel r j p f.val v := by
    funext i
    by_cases hi : i ∈ r.band j
    · obtain ⟨b, hb, eq⟩ := f.property.2.1 i hi
      simp only [relabel, ite_eq_left hi, eq, e b (Finset.mem_union_left _ hb)]
    simp only [relabel, ite_eq_right hi]
  rw [motion, motion, move C Finset.subset_union_left, move D Finset.subset_union_right, lab]

lemma motion_rebase (ready : Ready p (C ∪ D) u) (f : r.labels j C) (x : α) :
    motion r j p F C D f.val x =
      motion r j p F (Run.move p u C) (Run.move p u D) (relabel r j p f.val u) x ∘
        rebase p (C ∪ D) u := by
  funext v
  have lab : relabel r j p (relabel r j p f.val u) (rebase p (C ∪ D) u v) =
      relabel r j p f.val v :=
    congrArg (fun b : Channel => b.2.2) (moved_change ready Finset.subset_union_left 0 f v)
  rw [Function.comp_apply, motion, motion, move_rebase ready Finset.subset_union_left,
    move_rebase ready Finset.subset_union_right, lab]

variable [MeasurableSpace α]

lemma Terms.near (h : Terms r j p F K) (hη : 0 < r.a.η)
    (ok : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (f : r.labels j C) :
    ∀ᶠ u in 𝓝 (id : Map), Measurable (fun x => motion r j p F C D f.val x u) ∧
      ∀ x, Here (C ∪ D) u 7 (motion r j p F C D f.val x) K := by
  filter_upwards [sector_near ok hη] with u hu
  have union : Run.move p u (C ∪ D) = Run.move p u C ∪ Run.move p u D :=
    Finset.image_union ..
  let lab : r.labels j (Run.move p u C) :=
    ⟨_, label_ready (hu.1.sub Finset.subset_union_left) f⟩
  obtain ⟨meas, jets⟩ := h _ _ (union ▸ hu.2) (hu.1.disjoint dis) lab
  refine ⟨meas, fun x => ?_⟩
  rw [motion_rebase hu.1 f]
  apply Here.pull hu.1
  rw [union]
  exact (jets x).1.here

variable (μ : Measure α)

theorem Terms.integral [IsFiniteMeasure μ] (h : Terms r j p F K) (hη : 0 < r.a.η)
    (ok : r.sectorOK j p (C ∪ D)) (dis : Disjoint C D) (f : r.labels j C) :
    RegularAt (C ∪ D) 7 (fun u => ∫ x, motion r j p F C D f.val x u ∂μ)
      (K * μ.real univ) := by
  have near := h.near hη ok dis f
  exact integral_regular μ (near.mono fun _ i => i.1) (dom_of_here (near.mono fun _ i => i.2))
    (motion_reads f) (fun x => ((h C D ok dis f).2 x).2)

-- Reindex the two sums before differentiating. Both index sets on the
-- right hand side are independent of the motion.
lemma summed_move (F : Cloud → Cloud → Patch → α → ℝ) (ready : Ready p X u)
    (ok : r.sectorOK j p (Run.move p u X)) :
    summed r j p μ F (Run.move p u X) =
      (∑ D ∈ X.powerset, ∑' f : r.labels j (X \ D),
        ∫ x, motion r j p F (X \ D) D f.val x u ∂μ) / (r.a.R j:ℝ)^2 := by
  rw [summed, ite_eq_left ok, Run.move, Finset.powerset_image,
    Finset.sum_image (Finset.image_injOn_powerset_of_injOn ready.pairs)]
  refine congrArg (· / (r.a.R j:ℝ)^2) (Finset.sum_congr rfl fun D hD => ?_)
  rw [← Finset.image_sdiff_of_injOn ready.pairs (Finset.mem_powerset.mp hD)]
  obtain ⟨e, lab⟩ := move_labels (r := r) (j := j) (ready.sub (C := X \ D) Finset.sdiff_subset)
  change (∑' f : r.labels j (Run.move p u (X \ D)),
    ∫ x, F (Run.move p u (X \ D)) (Run.move p u D) f.val x ∂μ) = _
  rw [← e.tsum_eq]
  refine tsum_congr fun f => ?_
  rw [lab]
  rfl

end Orient.Evo.Action.Average
