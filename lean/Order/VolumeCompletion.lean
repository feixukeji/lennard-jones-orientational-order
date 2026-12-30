import Order.VolumeCompletionScene
import Order.VolumeCompletionMesh

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

theorem contour_image {e : Plane ≃ᵢ Plane} {b : Bool} (he : handed e b)
    {n : ℕ} (hn : 0 < n) {F G : Patch}
    (eq : ∀ v ∈ Concrete.boundary n, G (axis b v) = e (F v)) :
    (∀ x, inside n G (e x) ↔ inside n F x) ∧
    (∑ v ∈ Concrete.boundary n, Local.cross (G v) (G (Concrete.next v))) =
      ∑ v ∈ Concrete.boundary n, Local.cross (F v) (F (Concrete.next v)) := by
  exact ⟨Contour.interior he hn eq,Contour.area he hn eq⟩

theorem completion_image {a : Params} {j : ℕ} {p q : Period} {z : Plane}
    {C A : Cloud} {f X : Patch} {e : Plane ≃ᵢ Plane} {b o : Bool}
    (he : handed e b) (hp : Placed p z (C ∪ A)) (hq : Placed q (e z) (act e (C ∪ A)))
    (hr : 1000 ≤ a.R j) (η : 0 < a.η) (small : a.η ≤ q.L/4)
    (lab : f ∈ labels a j C)
    (m : X ∈ completions a j p (view a j p z C f) (down p A) o) :
    patchImage (a.R j) o e b X ∈ completions a j q
      (view a j q (e z) (act e C) (twist a j e b f)) (down q (act e A)) o := by
  let V := patch (a.R j) o
  let Y := patchImage (a.R j) o e b X
  have cp := hp.sub (C := C) Finset.subset_union_left
  have cq := hq.sub (act_sub e (show C ⊆ C ∪ A from Finset.subset_union_left))
  have lift (x) (hx : x ∈ C ∪ A) :
      liftAt q (e z) (Swap.End.rep q (imagePoint e x)).1 = e x.1 :=
    hq.lift (act_mem e hx)
  have poly {x} (hx : x ∈ C ∪ A) := polygon_image he hp hq (by omega : 0 < a.R j)
    Finset.subset_union_left lab hx
  have step := fun v (hv : v ∈ extend V) => completion_site hp m hv
  have hit (v) (hv : v ∈ V) : v ∈ extend V := Finset.mem_union_left _ hv
  have eq (v) (hv : v ∈ extend V) : Y v = e (X (axis b v)) := patchImage_eq _ _ _ hv
  obtain ⟨sep,dis,_,ina,out,fix,_,cover,off,inj,emb,area⟩ := m
  have room : a.η < 2*q.L/5 := by linarith only [η,small]
  refine ⟨separation_image hp hq room sep,disjoint_image hp hq dis,
    cq.repLabel_mem (twist_label e b lab),?_,?_,?_,?_,?_,?_,patchImage_inj e b inj,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := down_act_cases hy
    exact (poly (Finset.mem_union_right _ hx)).mpr
      (ina _ (Finset.mem_image_of_mem (Swap.End.rep p) hx))
  · intro y hy
    change y ∈ down q (act e C) at hy
    obtain ⟨x,hx,rfl⟩ := down_act_cases hy
    exact ⟨(q.wrap_spec (e x.1)).1,fun h => (out _ (Finset.mem_image_of_mem
      (Swap.End.rep p) hx)).2 ((poly (Finset.mem_union_left _ hx)).mp h)⟩
  · intro v hv
    have mv := (axis_band b).mpr hv
    have h := view_axis cp cq b lab mv
    rw [StarTransport.axis_inv] at h
    exact (eq v (hit v (band_patch o hv))).trans ((congrArg e (fix _ mv)).trans h.symm)
  · intro v hv
    obtain ⟨x,hx,ex,inA,bits⟩ := step _ ((axis_extend b).mpr hv)
    rw [axis_rad] at inA
    refine ⟨Swap.End.rep q (imagePoint e x),?_,
      (lift x hx).trans ((congrArg e ex).trans (eq _ hv).symm),
      (hq.act_rep_mem Finset.subset_union_right hx).trans inA,
      fun m => bits ((axis_patch b).mpr m)⟩
    change _ ∈ down q (act e C) ∪ down q (act e A)
    rw [← down_union,← act_union]
    exact down_act_mem e q hx
  · intro ho y hy
    obtain ⟨x,hx,rfl⟩ := down_act_cases hy
    obtain ⟨v,hv,ev⟩ := cover ho _ (Finset.mem_image_of_mem (Swap.End.rep p) hx)
    have h : x ∈ C ∪ A := Finset.mem_union_right _ hx
    have ex : X v = x.1 := ev.trans (hp.lift h)
    exact ⟨axis b v,(axis_patch b).mpr hv,(patchImage_axis e b X (hit v hv)).trans
      ((congrArg e ex).trans (lift _ h).symm)⟩
  · exact fun v hv => (ite_eq_right hv).trans (off v hv)
  · change embedded V X (Concrete.support p (down p C ∪ down p A)) at emb
    change embedded V Y (Concrete.support q (down q (act e C) ∪ down q (act e A)))
    rw [← down_union] at emb
    rw [← down_union,← act_union]
    refine embedded_image hp hq (fun v hv => eq v (hit _ hv)) ?_ emb
    intro v hv
    obtain ⟨x,hx,ex,_⟩ := step v (hit _ hv)
    exact Finset.mem_image.mpr ⟨x,hx,ex⟩
  have boundary (v) (hv : v ∈ Concrete.boundary (5*a.R j)) : Y (axis b v) = e (X v) :=
    patchImage_axis _ _ _ (hit _ (band_patch o (boundary_band hv)))
  exact area.trans_eq (contour_image he (by omega : 0 < 5*a.R j) boundary).2.symm

end Orient.Evo.Volume
