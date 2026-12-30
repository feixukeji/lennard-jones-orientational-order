import Order.RateTerms
import Order.RateLabels

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

def channelAt (a : Params) (i : ℕ) (p : Period) (w : Plane) (C : Cloud) (f : Patch) :
    Channel := (p.fold w,down p C,repLabel a i p f)

variable {a : Params} {i : ℕ} {L : ℝ} {z w : Plane} {C A : Cloud} {f : Patch} {p q : Period}

theorem match_band (h : RateCloud L z C p) (k : RateCloud L z C q) (hw : ‖w-z‖ ≤ 10*L)
    (lab : f ∈ labels a i C) :
    matchBand a i w p q (repLabel a i p f) (repLabel a i q f) := by
  intro v hv
  obtain ⟨x,hx,eq⟩ := lab.2.1 v hv
  simp only [repLabel,ite_eq_left hv,eq]
  exact lifted_shift h k hw hx

theorem match_polygon (h : RateCloud L z (C ∪ A) p) (k : RateCloud L z (C ∪ A) q)
    (hw : ‖w-z‖ ≤ 10*L) (hr : 0 < a.R i) (lab : f ∈ labels a i C)
    {x : Plane × Bits} (m : x ∈ C ∪ A) :
    (rep q x).1 ∈ polygon a i q (channelAt a i q w C f) ↔
      (rep p x).1 ∈ polygon a i p (channelAt a i p w C f) := by
  let F := fun b : Period => liftAt b (b.fold w) ∘ repLabel a i b f
  have bandEq := match_band (h.sub Finset.subset_union_left) (k.sub Finset.subset_union_left) hw lab
  have contour (v) (hv : v ∈ Concrete.boundary (5*a.R i)) :
      F q v = F p v + centreShift p q w := by
    have radEq := boundary_iff.mp hv
    exact bandEq v ⟨radEq.ge,by omega⟩
  simp only [polygon,rep,channelAt,Set.mem_ofPred_eq,(q.wrap_spec x.1).1,(p.wrap_spec x.1).1,
    true_and,lifted_shift h k hw m]
  exact (shifted_contour (by positivity : 0 < 5*a.R i) contour).1 _

theorem match_assignment (h : RateCloud L z (C ∪ A) p) (k : RateCloud L z (C ∪ A) q)
    (hw : ‖w-z‖ ≤ 10*L) {x : Plane × Bits} (m : x ∈ C ∪ A) :
    liftAt q (q.fold w) (rep q x).1 =
      liftAt p (p.fold w) (rep p x).1+centreShift p q w ∧
    (rep q x ∈ down q A ↔ rep p x ∈ down p A) := by
  have mem {b : Period} (g : RateCloud L z (C ∪ A) b) : rep b x ∈ down b A ↔ x ∈ A := by
    rw [down_rep]
    refine ⟨?_,Finset.mem_image_of_mem _⟩
    intro hx
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hx
    exact g.injective (Finset.mem_union_right C hy) m eq ▸ hy
  exact ⟨lifted_shift h k hw m,(mem k).trans (mem h).symm⟩

end Orient.Swap.End
