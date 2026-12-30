import Order.VolumeCompletionContour
import Order.VolumeCompletionLabels

/-! Membership and geometry of the same scene in two period cells. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

variable {a : Params} {j : ℕ} {p q : Period} {z : Plane}
  {C A D : Cloud} {f X : Patch} {e : Plane ≃ᵢ Plane} {b o : Bool} {x : Plane × Bits}

lemma down_act_mem (e : Plane ≃ᵢ Plane) (q : Period) (hx : x ∈ D) :
    Swap.End.rep q (imagePoint e x) ∈ down q (act e D) :=
  Finset.mem_image_of_mem (Swap.End.rep q) (act_mem e hx)

lemma down_act_cases {y : Plane × Bits} (hy : y ∈ down q (act e D)) :
    ∃ x ∈ D, y = Swap.End.rep q (imagePoint e x) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨x,hx,rfl⟩

lemma Placed.act_rep_mem (h : Placed q (e z) (act e D)) (sub : A ⊆ D) (hx : x ∈ D) :
    Swap.End.rep q (imagePoint e x) ∈ down q (act e A) ↔ x ∈ A :=
  (h.rep_mem (act_sub e sub) (act_mem e hx)).trans act_iff

lemma separation_image (hp : Placed p z (C ∪ A)) (hq : Placed q (e z) (act e (C ∪ A)))
    {η : ℝ} (small : η < 2*q.L/5) (sep : separated p η (down p C ∪ down p A)) :
    separated q η (down q (act e C) ∪ down q (act e A)) := by
  rw [← down_union] at sep
  rw [← down_union,← act_union]
  exact hq.separation_of_lt small (act_separation e (hp.plane sep))

lemma disjoint_image (hp : Placed p z (C ∪ A)) (hq : Placed q (e z) (act e (C ∪ A)))
    (d : Disjoint (down p C) (down p A)) :
    Disjoint (down q (act e C)) (down q (act e A)) := by
  rw [act_union] at hq
  exact hq.disjoint.mpr (act_disjoint e (hp.disjoint.mp d))

lemma polygon_image (he : handed e b) (hp : Placed p z D) (hq : Placed q (e z) (act e D))
    (hr : 0 < a.R j) (sub : C ⊆ D) (lab : f ∈ labels a j C) (hx : x ∈ D) :
    q.wrap (e x.1) ∈ polygon a j q (view a j q (e z) (act e C) (twist a j e b f)) ↔
      p.wrap x.1 ∈ polygon a j p (view a j p z C f) := by
  let F := liftAt p z ∘ repLabel a j p f
  let G := liftAt q (e z) ∘ repLabel a j q (twist a j e b f)
  have eq (v) (hv : v ∈ Concrete.boundary (5*a.R j)) : G (axis b v) = e (F v) :=
    view_axis (hp.sub sub) (hq.sub (act_sub e sub)) b lab (boundary_band hv)
  have new : liftAt q (e z) (q.wrap (e x.1)) = e x.1 := hq.lift (act_mem e hx)
  simp only [polygon,view,Set.mem_ofPred_eq,(q.wrap_spec (e x.1)).1,(p.wrap_spec x.1).1,
    true_and,new,hp.lift hx]
  exact Contour.interior he (by omega : 0 < 5*a.R j) eq _

lemma completion_site (hp : Placed p z (C ∪ A))
    (m : X ∈ completions a j p (view a j p z C f) (down p A) o)
    {v : Lattice} (hv : v ∈ extend (patch (a.R j) o)) :
    ∃ x ∈ C ∪ A, x.1 = X v ∧ (x ∈ A ↔ rad v < 5*a.R j) ∧
      (v ∈ patch (a.R j) o → ∀ k ∈ x.2, a.topBit j < k) := by
  obtain ⟨y,hy,eq,inside,bits⟩ := m.2.2.2.2.2.2.1 v hv
  change y ∈ down p C ∪ down p A at hy
  rw [← down_union,down_rep] at hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨x,hx,(hp.lift hx).symm.trans eq,
    (hp.rep_mem Finset.subset_union_right hx).symm.trans inside,bits⟩

end Orient.Evo.Volume
