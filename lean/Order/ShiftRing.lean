import Order.RingPatch
import Order.ForwardMean
import Order.ExitTuning

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem shift_ring {r : Run} {j i : ℕ} {p : Period} {X : Cloud} {c : Plane} {P : Patch}
    (h : ringPatch r j p X i c P) (w : Lattice) :
    ringPatch r j p X i c (fun z => P z+p.shift w) := by
  intro z hz
  obtain ⟨m,l,u,cy⟩ := h z hz
  have sep : sepDist p c (P z+p.shift w) = sepDist p c (P z) := by
    simpa only [p.shift_zero,add_zero] using p.sep_shift c (P z) 0 w
  rw [sep]
  have mem : P z+p.shift w ∈ support p X := by
    simpa only [p.shift_neg,sub_neg_eq_add] using Fibre.shifted_support m (-w)
  refine ⟨mem,l,u,?_,?_⟩
  · intro y hy near
    obtain ⟨k,e⟩ := cy.1 _ (Fibre.shifted_support hy w) (by
      rw [Orient.near,sub_right_comm,sub_sub]
      exact ⟨fun eq => near.1 (sub_eq_iff_eq_add.mp eq),near.2⟩)
    exact ⟨k,eq_sub_iff_add_eq.mp e⟩
  intro k
  simp only [Fibre.fan,add_sub_add_right_eq_sub]
  exact cy.2 k

def anchor (a : Params) (i : ℕ) (c : Plane) (P : Patch) :=
  ∃ v, v ∈ patch (a.R i) true ∧ -v ∈ patch (a.R i) true ∧
    ‖P v-c‖ ≤ 20*a.R i ∧ ‖P (-v)-c‖ ≤ 20*a.R i ∧
    ‖P v+P (-v)-((2:ℝ) • c)‖ ≤ discRadius a i/4

lemma anchor_shift {a : Params} {i : ℕ} {c : Plane} {P : Patch}
    (h : anchor a i c P) (w : Plane) : anchor a i (c+w) (fun v => P v+w) := by
  obtain ⟨v,hv,hn,d,e,f⟩ := h
  refine ⟨v,hv,hn,by rwa [add_sub_add_right_eq_sub],by rwa [add_sub_add_right_eq_sub],?_⟩
  rw [add_add_add_comm,smul_add,two_smul ℝ w,add_sub_add_right_eq_sub]
  exact f

end Orient.Rec
