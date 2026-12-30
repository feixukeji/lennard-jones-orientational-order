import Order.VolumeCompletionGeometry
import Order.VolumeCompletionAxes

/-! Transport the embedded triangular mesh, including both the exclusion
of additional particles and intersections of distinct closed triangles. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End StarTransport

variable {p q : Period} {z : Plane} {C : Cloud} {R : ℕ} {o b : Bool}
  {X Y : Patch} {e : Plane ≃ᵢ Plane}

lemma image_hull (e : Plane ≃ᵢ Plane) (S : Set Plane) :
    convexHull ℝ (e '' S) = e '' convexHull ℝ S :=
  (AffineMap.image_convexHull e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap S).symm

namespace Mesh

def tri (X : Patch) (i : Lattice × Fin 6) : Set Plane :=
  {X i.1,X (i.1+eu i.2),X (i.1+eu (i.2+1))}

lemma triangle (eq : ∀ v ∈ patch R o, Y v = e (X (axis b v))) {i}
    (hi : i ∈ faces (patch R o)) :
    ∃ j ∈ faces (patch R o), tri Y i = e '' tri X j := by
  obtain ⟨v,a⟩ := i
  have h := Finset.mem_filter.mp hi
  have hv : v ∈ patch R o := (Finset.mem_product.mp h.1).1
  have hu : v+eu a ∈ patch R o := h.2.1
  have hw : v+eu (a+1) ∈ patch R o := h.2.2
  cases b with
  | false =>
    refine ⟨(v,a),hi,?_⟩
    simp only [tri,eq _ hv,eq _ hu,eq _ hw,axis,reduceCtorEq,↓reduceIte,
      Set.image_insert_eq,Set.image_singleton]
  | true =>
    have u : axis true (v+eu a) = axis true v+eu (-a+1) := by
      rw [axis_add,axis_eu,show spoke true a = -a+1 by change 1-a = _; abel]
    have w : axis true (v+eu (a+1)) = axis true v+eu (-a) := by
      rw [axis_add,axis_eu,show spoke true (a+1) = -a by change 1-(a+1) = _; abel]
    refine ⟨(axis true v,-a),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(axis_patch true).mpr hv,Finset.mem_univ _⟩,
        w ▸ (axis_patch true).mpr hw,u ▸ (axis_patch true).mpr hu⟩,?_⟩
    simp only [tri,eq _ hv,eq _ hu,eq _ hw,u,w,Set.image_insert_eq,Set.image_singleton]
    rw [Set.pair_comm (e (X (axis true v + eu (-a+1))))]

lemma radius (hq : Placed q z C) (mem : ∀ v ∈ patch R o, Y v ∈ C.image Prod.fst)
    {i} (hi : i ∈ faces (patch R o)) {u : Plane} (hu : u ∈ convexHull ℝ (tri Y i)) :
    ‖u-z‖ ≤ 3*q.L/10 := by
  have sub : tri Y i ⊆ Metric.closedBall z (3*q.L/10) := by
    obtain ⟨m,m₁,m₂⟩ := Finset.mem_filter.mp hi
    have vertex (v) (hv : v ∈ patch R o) : Y v ∈ Metric.closedBall z (3*q.L/10) :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq.near_site (mem _ hv))
    exact Set.insert_subset (vertex _ (Finset.mem_product.mp m).1)
      (Set.insert_subset (vertex _ m₁) (Set.singleton_subset_iff.mpr (vertex _ m₂)))
  simpa only [dist_eq_norm] using
    Metric.mem_closedBall.mp (convexHull_min sub (convex_closedBall _ _) hu)

end Mesh

lemma embedded_image (hp : Placed p z C) (hq : Placed q (e z) (act e C))
    (eq : ∀ v ∈ patch R o, Y v = e (X (axis b v)))
    (mem : ∀ v ∈ patch R o, X v ∈ C.image Prod.fst)
    (emb : embedded (patch R o) X (Concrete.support p (down p C))) :
    embedded (patch R o) Y (Concrete.support q (down q (act e C))) := by
  have new (v) (hv : v ∈ patch R o) : Y v ∈ (act e C).image Prod.fst := by
    rw [eq _ hv,act_sites]
    exact mem _ ((axis_patch b).mpr hv)
  intro i hi
  obtain ⟨j,hj,ej⟩ := Mesh.triangle eq hi
  constructor
  · rintro u ⟨supp,hull⟩
    have s := (hq.supported (Mesh.radius hq new hi hull)).mp supp
    change u ∈ convexHull ℝ (Mesh.tri Y i) at hull
    rw [ej,image_hull] at hull
    obtain ⟨v,hv,rfl⟩ := hull
    change e v ∈ Mesh.tri Y i
    rw [ej,e.injective.mem_set_image]
    exact (emb j hj).1 ⟨hp.support_site ((act_sites e C v).mp s),hv⟩
  intro k hk u hu
  obtain ⟨l,hl,el⟩ := Mesh.triangle eq hk
  change u ∈ convexHull ℝ (Mesh.tri Y i) ∩ convexHull ℝ (Mesh.tri Y k) at hu
  change u ∈ convexHull ℝ (Mesh.tri Y i ∩ Mesh.tri Y k)
  rw [ej,el,image_hull,image_hull] at hu
  rw [ej,el,← Set.image_inter e.injective,image_hull]
  obtain ⟨⟨v,hv,rfl⟩,hit⟩ := hu
  exact ⟨v,(emb j hj).2 l hl ⟨hv,e.injective.mem_set_image.mp hit⟩,rfl⟩

end Orient.Evo.Volume
