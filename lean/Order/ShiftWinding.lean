import Orient.Swap.Local

noncomputable section
open LJ LJ.Local Finset Set
open scoped Classical
namespace Orient.Swap.End
open Concrete

theorem shifted_contour {n : ℕ} {F G : Patch} {z : Plane} (hn : 0 < n)
    (eq : ∀ v ∈ Concrete.boundary n, G v = F v + z) :
    (∀ x, inside n G (x+z) ↔ inside n F x) ∧
    (∑ v ∈ Concrete.boundary n, Local.cross (G v) (G (Concrete.next v))) =
      ∑ v ∈ Concrete.boundary n, Local.cross (F v) (F (Concrete.next v)) := by
  constructor
  · intro x
    unfold inside
    apply and_congr
    · refine forall_congr' fun v => forall_congr' fun hv => ?_
      rw [eq v hv,eq _ (next_step hn hv).1,add_comm x z,add_comm (F v) z,
        add_comm (F (Concrete.next v)) z,mem_segment_translate]
    · apply iff_of_eq
      apply congrArg (fun r : ℝ => Real.pi < r)
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [eq v hv,eq _ (next_step hn hv).1,add_sub_add_right_eq_sub]
  have delta (v) (hv : v ∈ Concrete.boundary n) :
      Local.cross (G v) (G (Concrete.next v)) =
        Local.cross (F v) (F (Concrete.next v)) +
          (Local.cross z (F (Concrete.next v)) - Local.cross z (F v)) := by
    rw [eq v hv,eq _ (next_step hn hv).1]
    simp only [Local.cross,PiLp.add_apply]
    ring
  rw [Finset.sum_congr rfl delta,Finset.sum_add_distrib,
    boundary_sum hn (fun v => Local.cross z (F v)),add_zero]

private lemma shifted_hull {A B : Set Plane} {z : Plane}
    (h : ∀ y, y ∈ B ↔ y-z ∈ A) (y : Plane) :
    y ∈ convexHull ℝ B ↔ y-z ∈ convexHull ℝ A := by
  let f := (AffineEquiv.constVAdd ℝ Plane z).toAffineMap
  have mem (s : Set Plane) (u : Plane) : u ∈ f '' s ↔ u-z ∈ s := by
    change u ∈ (fun x => z+x) '' s ↔ _
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [add_sub_cancel_left]
    exact fun hu => ⟨_,hu,add_sub_cancel ..⟩
  have eq : B = f '' A := Set.ext fun u => (h u).trans (mem A u).symm
  rw [eq,← AffineMap.image_convexHull,mem]

theorem shifted_mesh {F G : Patch} {z : Plane} {S T : Set Plane} {V : Finset Lattice}
    {x : Plane} {d : ℝ} (eq : ∀ v ∈ V, G v = F v + z)
    (near : ∀ v ∈ V, ‖F v-x‖ ≤ d)
    (same : ∀ y, ‖y-x‖ ≤ d → (y ∈ S ↔ y+z ∈ T)) (emb : embedded V F S) :
    embedded V G T := by
  let tri (P : Patch) (i : Lattice × Fin 6) : Set Plane :=
    {P i.1,P (i.1+eu i.2),P (i.1+eu (i.2+1))}
  have shift (i) (hi : i ∈ faces V) (y : Plane) : y ∈ tri G i ↔ y-z ∈ tri F i := by
    obtain ⟨m,h₁,h₂⟩ := Finset.mem_filter.mp hi
    simp only [tri,eq _ (Finset.mem_product.mp m).1,eq _ h₁,eq _ h₂,
      Set.mem_insert_iff,Set.mem_singleton_iff,sub_eq_iff_eq_add]
  have pull (i) (hi : i ∈ faces V) := shifted_hull (shift i hi)
  intro i hi
  constructor
  · rintro y ⟨hy,hull⟩
    have hit := (pull i hi y).mp hull
    have sub : tri F i ⊆ Metric.closedBall x d := by
      obtain ⟨m,h₁,h₂⟩ := Finset.mem_filter.mp hi
      have vertex (v) (hv : v ∈ V) : F v ∈ Metric.closedBall x d :=
        Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact near v hv)
      exact Set.insert_subset (vertex _ (Finset.mem_product.mp m).1)
        (Set.insert_subset (vertex _ h₁) (Set.singleton_subset_iff.mpr (vertex _ h₂)))
    have dist := Metric.mem_closedBall.mp (convexHull_min sub (convex_closedBall x d) hit)
    rw [dist_eq_norm] at dist
    have mem : y-z ∈ S := (same _ dist).mpr (by rwa [sub_add_cancel])
    exact (shift i hi y).mpr ((emb i hi).1 ⟨mem,hit⟩)
  · intro j hj y hy
    have inter (u : Plane) : u ∈ tri G i ∩ tri G j ↔ u-z ∈ tri F i ∩ tri F j :=
      and_congr (shift i hi u) (shift j hj u)
    exact (shifted_hull inter y).mpr ((emb i hi).2 j hj
      ⟨(pull i hi y).mp hy.1,(pull j hj y).mp hy.2⟩)

end Orient.Swap.End
