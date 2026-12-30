import Order.ChartSpin

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def misalignment (a : G.Angles) (s : G.Sites) (v : Lattice) (z : InputVec b) :=
  G.localAxes a s (G.diff true (axesBack (G.toFrames a) z) s v) - G.sampleMap false s v z

lemma moving_components (a : G.Angles) (s : G.Sites) (z : InputVec b) :
    G.localAxes a s (G.lift (axesBack (G.toFrames a) z) s.1) =
      G.components false ((flatten b).symm z) s := by
  rw [localAxes, LinearIsometryEquiv.trans_apply, components]
  apply congrArg (G.axes false s)
  by_cases active : s.1 ∈ G.ext.active
  · obtain ⟨i,_,eq⟩ := mem_image.mp active
    rw [← eq, G.at_map, G.at_map]
    exact (G.toFrames a i).apply_symm_apply ((flatten b).symm z i)
  rw [G.at_pin _ _ active, G.at_pin _ _ active, map_zero]

lemma misalignment_eq (a : G.Angles) (s : G.Sites) (v : Lattice) (z : InputVec b) :
    let e := move G.frame v s
    let X := G.components false ((flatten b).symm z) e
    G.misalignment a s v z = rotP (G.siteTurn a s e) X - X := by
  intro e X
  let u := axesBack (G.toFrames a) z
  have aligned (i : G.Sites) : G.localAxes a i (G.components true u i) =
      G.components false ((flatten b).symm z) i := G.moving_components a i z
  change G.localAxes a s (G.diff true u s v) - G.diff false ((flatten b).symm z) s v = _
  rw [G.diff_eq, G.diff_eq, map_sub, aligned s, sub_sub_sub_cancel_right,
    G.axes_relation a s e, aligned e]

lemma misalignment_sq (a : G.Angles) (s : G.Sites) (v : Lattice) (z : InputVec b) :
    let e := move G.frame v s
    ‖G.misalignment a s v z‖^2 ≤
      4*G.siteTurn a s e ^ 2 * ‖G.lift ((flatten b).symm z) e.1‖^2 := by
  intro e
  rw [G.misalignment_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (turn_bound (G.siteTurn a s e)
    (G.components false ((flatten b).symm z) e)) 2).trans_eq ?_
  rw [mul_pow, mul_pow, sq_abs, components, LinearIsometryEquiv.norm_map]
  norm_num

end Orient.Vib.Pinned.Net
