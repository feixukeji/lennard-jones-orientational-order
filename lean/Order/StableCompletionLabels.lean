import Order.StableCompletionWinding
import Order.StableCompletionOrientation

/-! Transport the actual channel assignment, including the labels on
the boundary and the converse labelling condition for a filled disc. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap.Jet.Stable.Shift
open Concrete

variable {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {ν : Channel}
  {A : Cloud} {o : Bool} {F : Patch} {u : Map} {v : Lattice} {b : Plane × Bits}
  (h : Shift a l j p ν A o F u)
include h

private lemma push_mem (hb : b ∈ ν.2.1 ∪ A) :
    push p u b ∈ Run.move p u A ↔ b ∈ A := by
  constructor
  · intro mem
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp mem
    exact (h.push_inj (Finset.mem_union_right _ hx) hb e) ▸ hx
  exact fun m => Finset.mem_image_of_mem (push p u) m

private lemma band_eq (hv : v ∈ band a j) :
    carried a j p o u F v = liftAt p ν.1 (p.wrap (u (ν.2.2 v))) := by
  obtain ⟨x,hx,e⟩ := h.good.2.2.1.2.1 v hv
  have eq := h.good.2.2.2.2.2.1 v hv
  rw [e] at eq ⊢
  exact (h.lift_eq (Finset.mem_union_left _ hx)
    (Finset.mem_union_left _ (band_patch o hv)) eq.symm).symm

private lemma polygon_iff (U : Correction) (hb : b ∈ ν.2.1 ∪ A) :
    let μ := moved (run a U) j p ν.1 ν.2.1 ν.2.2 u
    (push p u b).1 ∈ polygon a j p μ ↔ b.1 ∈ polygon a j p ν := by
  intro μ
  have hn : 0 < 5*a.R j := by have := h.rp; omega
  have old (w) (hw : w ∈ Concrete.boundary (5*a.R j)) :
      F w = (liftAt p ν.1 ∘ ν.2.2) w := h.good.2.2.2.2.2.1 w (boundary_band hw)
  have new (w) (hw : w ∈ Concrete.boundary (5*a.R j)) :
      carried a j p o u F w = (liftAt p μ.1 ∘ μ.2.2) w := by
    have m : w ∈ band a j := boundary_band hw
    change _ = liftAt p ν.1 (if w ∈ band a j then p.wrap (u (ν.2.2 w)) else 0)
    rw [ite_eq_left m]
    exact h.band_eq m
  constructor
  · intro g
    exact ⟨h.dom _ hb,inside_congr hn old ((h.point_iff hb).mp
      (inside_congr hn (fun w hw => (new w hw).symm) g.2))⟩
  intro g
  exact ⟨wrap_mem ..,inside_congr hn new ((h.point_iff hb).mpr
    (inside_congr hn (fun w hw => (old w hw).symm) g.2))⟩

lemma completion (U : Correction) (sep : separated p a.η (Run.move p u (ν.2.1 ∪ A))) :
    carried a j p o u F ∈ completions a j p (moved (run a U) j p ν.1 ν.2.1 ν.2.2 u)
      (Run.move p u A) o := by
  let r := run a U
  have union : Run.move p u (ν.2.1 ∪ A) = Run.move p u ν.2.1 ∪ Run.move p u A :=
    Finset.image_union ..
  rw [union] at sep
  have sub : ν.2.1.image Prod.fst ⊆ (ν.2.1 ∪ A).image Prod.fst :=
    Finset.image_subset_image Finset.subset_union_left
  have ready : Ready p ν.2.1 u := h.ready.mono (fun _ m => sub m)
  have label := label_ready (r := r) (j := j) ready ⟨ν.2.2,h.good.2.2.1⟩
  refine ⟨sep,h.apart,label,?_,?_,?_,?_,?_,fun _ hv => ite_eq_right hv,
    h.injective,h.mesh,h.orientation⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact (h.polygon_iff U (Finset.mem_union_right _ hb)).mpr (h.good.2.2.2.1 _ hb)
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨wrap_mem ..,fun g => (h.good.2.2.2.2.1 _ hb).2
      ((h.polygon_iff U (Finset.mem_union_left _ hb)).mp g)⟩
  · intro w hw
    change _ = liftAt p ν.1 (if w ∈ band a j then p.wrap (u (ν.2.2 w)) else 0)
    rw [ite_eq_left hw]
    exact h.band_eq hw
  · intro w hw
    obtain ⟨x,hx,e,mem,off⟩ := h.good.2.2.2.2.2.2.1 _ hw
    refine ⟨push p u x,?_,h.lift_eq hx hw e,(h.push_mem hx).trans mem,off⟩
    change push p u x ∈ Run.move p u ν.2.1 ∪ Run.move p u A
    rw [← union]
    exact Finset.mem_image_of_mem (push p u) hx
  intro old x hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,hw,e⟩ := h.good.2.2.2.2.2.2.2.1 old _ hb
  exact ⟨w,hw,(h.lift_eq (Finset.mem_union_right _ hb) (Finset.mem_union_left _ hw) e.symm).symm⟩

end Orient.Swap.Jet.Stable.Shift
