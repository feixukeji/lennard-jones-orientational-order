import Order.DiscFrame
import Order.TurnSymmetry
import Order.DirectionEdge

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.DiscFrame
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {i : Fin b.free}
    {c : AtRoot p b y l u i} {f : Fans b p y l} (g : DiscFrame c f) (a : Fin b.free → ℝ)

def axes (v : Lattice) : Plane ≃ₗᵢ[ℝ] Plane :=
  (rotP (a (g.node v))).trans (symmetry (g.angle v) false).Q

lemma axes_step (v : Lattice) (k : Fin 6) :
    g.axes a v (Fans.direction a (g.directed v k)) = pt (eu k) := by
  simp only [axes,LinearIsometryEquiv.trans_apply,Fans.direction,directed,
    LinearIsometryEquiv.apply_symm_apply]
  exact (symmetry_eu (g.angle v) false (k-g.angle v)).trans (by simp [indexDir])

lemma axes_normal (v : Lattice) (x : Plane) :
    g.axes a v (rotJ x) = rotJ (g.axes a v x) := by
  simp [axes,normal_turn,symmetry_normal,signed]

lemma axes_turn (v : Lattice) (x : Plane) (t : ℝ) :
    g.axes a v (rotP t x) = rotP t (g.axes a v x) := by
  rw [expand_turn,map_add,map_smul,map_smul,g.axes_normal,← expand_turn]

theorem axes_next (lab : Fans.Labels (b := b) (p := p) (y := y))
    {v : Lattice} (hv : ‖pt v‖ ≤ 3/5*u) (k : Fin 6)
    (hn : ‖pt (v+eu k)‖ ≤ 3/5*u) (x : Plane) :
    g.axes a v x = rotP (f.rotation a (g.directed v k)) (g.axes a (v+eu k) x) := by
  let d := Fans.direction a (g.directed v k)
  let δ := f.rotation a (g.directed v k)
  have hd : ‖d‖ = 1 := by simp [d, Fans.direction, Rigid.unit_norm]
  have along : g.axes a v d = rotP δ (g.axes a (v+eu k) d) := by
    unfold d δ
    rw [g.axes_step, ← g.axes_turn, f.rotate_direction a lab (g.against v hv k hn),
      map_neg, g.axes_step, show pt (eu (k+3)) = -pt (eu k) from Rigid.unit_neg k, neg_neg]
  have normal : g.axes a v (rotJ d) = rotP δ (g.axes a (v+eu k) (rotJ d)) := by
    rw [g.axes_normal, g.axes_normal, normal_turn, along]
  refine congrFun (ext_direction (A := g.axes a v) (B := fun z => rotP δ (g.axes a (v+eu k) z))
    hd along normal ?_ ?_) x
  all_goals
    intros
    simp only [map_add, map_smul]

end Orient.Vib.DiscFrame
