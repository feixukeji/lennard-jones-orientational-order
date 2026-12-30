import Order.StableCompletionGeometry
import Orient.Rigid.Plane

/-! Transport of the lifted support, labelled sites, and embedded triangles. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.Stable
open Concrete

abbrev carried (a : Params) (j : ℕ) (p : Period) (o : Bool) (u : Map) (F : Patch) :=
  carry p (extend (patch (a.R j) o)) u F

def push (p : Period) (u : Map) (x : Plane × Bits) : Plane × Bits := (p.wrap (u x.1),x.2)

variable {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {ν : Channel}
  {A : Cloud} {o : Bool} {F : Patch} {u : Map} {v : Lattice} {x y : Plane}

lemma edge_change {x' y' : Plane} {ε : ℝ} (hx : ‖x'-x‖ ≤ ε) (hy : ‖y'-y‖ ≤ ε) :
    ‖(x'-y')-(x-y)‖ ≤ 2*ε := by
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add hx hy).trans_eq (two_mul _).symm)

namespace Shift
variable (h : Shift a l j p ν A o F u)
include h

lemma push_inj : InjOn (push p u) ↑(ν.2.1 ∪ A) := by
  intro x hx y hy e
  exact Prod.ext (h.ready (Finset.mem_image_of_mem _ hx)
    (Finset.mem_image_of_mem _ hy) (congrArg Prod.fst e)) (Prod.mk.inj e).2

lemma apart : Disjoint (Run.move p u ν.2.1) (Run.move p u A) := by
  refine Finset.disjoint_left.mpr fun b hb hb' => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hb'
  have same := h.push_inj (Finset.mem_union_right _ hy) (Finset.mem_union_left _ hx) e
  exact Finset.disjoint_left.mp h.good.2.1 hx (same ▸ hy)

lemma lift_small (hx : x ∈ support p (ν.2.1 ∪ A)) : ‖liftMotion p u x-x‖ ≤ l j/10000 := by
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp ((support_wrap h.dom x).mp hx)
  rw [liftMotion,add_sub_cancel_left,← eq]
  exact h.small b hb

omit h in
lemma read (hv : v ∈ extend (patch (a.R j) o)) :
    carried a j p o u F v = liftMotion p u (F v) := ite_eq_left hv

lemma close (hv : v ∈ extend (patch (a.R j) o)) :
    ‖carried a j p o u F v-F v‖ ≤ l j/10000 := by
  rw [read hv]
  exact h.lift_small (h.support_mem hv)

lemma short (hv : v ∈ extend (patch (a.R j) o)) :
    ‖carried a j p o u F v-ν.1‖ ≤ 36*K₀ a*a.R j :=
  (norm_sub_le_norm_sub_add_norm_sub _ (F v) _).trans
    (by linarith only [h.close hv,h.radius hv,h.length_le,h.size.pos])

lemma lift_eq {b : Plane × Bits} (hb : b ∈ ν.2.1 ∪ A)
    (hv : v ∈ extend (patch (a.R j) o)) (eq : liftAt p ν.1 b.1 = F v) :
    liftAt p ν.1 (push p u b).1 = carried a j p o u F v := by
  have near := h.short hv
  rw [read hv] at near ⊢
  have wrap : p.wrap (F v) = b.1 := by rw [← eq,wrap_liftAt _ (h.dom b hb)]
  have w := End.lift_wrap (p := p) (near.trans (by linarith only [h.long,p.pos]))
  rw [liftMotion_wrap,wrap] at w
  exact w

lemma injective : InjOn (carried a j p o u F) ↑(extend (patch (a.R j) o)) := by
  intro i hi k hk e
  rw [read hi,read hk] at e
  exact h.good.2.2.2.2.2.2.2.2.2.1 hi hk
    (liftMotion_inj h.dom h.ready (h.support_mem hi) (h.support_mem hk) e)

lemma step_close (hv : v ∈ patch (a.R j) o) (i : Fin 6) :
    let W := carried a j p o u F
    ‖(W (v+eu i)-W v)-(F (v+eu i)-F v)‖ ≤ 2*(l j/10000) :=
  edge_change (h.close (spoke_mem hv i)) (h.close (Finset.mem_union_left _ hv))

lemma new_edge (hv : v ∈ patch (a.R j) o) (i : Fin 6) :
    let W := carried a j p o u F
    ‖W (v+eu i)-W v‖ ≤ 1.01*l j := by
  intro W
  exact (norm_le_norm_sub_add _ (F (v+eu i)-F v)).trans
    (by linarith only [h.step_close hv i,(h.edge hv i).2,h.size.pos])

lemma new_cross (hv : v ∈ patch (a.R j) o) (i : Fin 6) :
    let W := carried a j p o u F
    0 < Local.cross (W (v+eu i)-W v) (W (v+eu (i+1))-W v) := by
  intro W
  have change := Rigid.cross_change (F (v+eu i)-F v) (F (v+eu (i+1))-F v)
    (W (v+eu i)-W v) (W (v+eu (i+1))-W v)
  rw [dist_comm (F (v+eu i)-F v),dist_comm (F (v+eu (i+1))-F v),dist_eq_norm,dist_eq_norm] at change
  have lp := h.size.pos
  have a₁ := mul_le_mul (h.step_close hv i) (h.edge hv (i+1)).2 (norm_nonneg _) (by positivity)
  have a₂ := mul_le_mul (h.new_edge hv i) (h.step_close hv (i+1)) (norm_nonneg _) (by positivity)
  linarith only [change,h.area hv i,a₁,a₂,sq_pos_of_pos lp]

lemma mesh : embedded (patch (a.R j) o) (carried a j p o u F)
    (support p (Run.move p u ν.2.1 ∪ Run.move p u A)) := by
  have union : Run.move p u ν.2.1 ∪ Run.move p u A = Run.move p u (ν.2.1 ∪ A) :=
    (Finset.image_union ..).symm
  rw [union,liftMotion_support h.dom]
  refine mesh_embedded h.size.pos ?_ (fun _ hv i _ => h.new_edge hv i) ?_
  · intro i hi
    exact ⟨F i,h.support_mem (Finset.mem_union_left _ hi),(read (Finset.mem_union_left _ hi)).symm⟩
  rintro i hi _ ⟨x,hx,rfl⟩ ne
  have m : i ∈ extend (patch (a.R j) o) := Finset.mem_union_left _ hi
  have old := h.distant hi hx (fun e => ne (by rw [e,read m]))
  have b := edge_change (h.lift_small hx) (h.close m)
  have diff := (abs_norm_sub_norm_le _ _).trans b
  linarith only [(abs_le.mp diff).1,old,h.size.pos]

end Shift
end Orient.Swap.Jet.Stable
