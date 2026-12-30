import Order.PhysicalFamily

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {m : ℕ} {a : Params}

lemma physicalOp_norm (A : Frames b) (a : Params) (i : TestIndex b m) (x : InputVec b) :
    ‖G.physicalOp A a i x‖ =
      ‖G.contrast a true (G.root i.1) i.2.1.val i.2.2 (axesBack A x)‖ := by
  let X := G.diff true (axesBack A x) (G.root i.1)
  let F := (tests (2^i.2.1.val)).get i.2.2
  let c := √(2^i.2.1.val)/(a.b*√a.β)
  have mem : F ∈ tests (2^i.2.1.val) := List.get_mem _ _
  change ‖c • fourCoords (F (A i.1 ∘ X))‖ = ‖c • fourCoords (F X)‖
  rw [norm_smul, norm_smul, fourCoords_norm, fourCoords_norm, test_isometry _ _ mem]
  simp only [frob, LinearIsometryEquiv.norm_map]

lemma physicalOp_dual (A : Frames b) (hb : 0 < a.b) (ht : 0 < a.β)
    (i : TestIndex b m) (ok : G.chartAt (G.root i.1) (8*2^i.2.1.val)) (z : InputVec b) :
    ‖G.physicalOp A a i z‖^2 ≤ 64/(a.b^2*a.β*2^i.2.1.val)*G.gradient true (axesBack A z) := by
  rw [G.physicalOp_norm]
  exact G.contrast_dual hb ht true ok i.2.2 (axesBack A z)

lemma physical_error (A : Frames b) (a : Params) (i : TestIndex b m) (z : InputVec b) :
    (G.physicalOp A a i - G.operator a i) z =
      (√(2^i.2.1.val)/(a.b*√a.β)) • testCoords i
        (G.inFrame A i.1 z - G.diff false ((flatten b).symm z) (G.root i.1)) := by
  rw [sub_apply, map_sub, smul_sub]
  rfl

end Orient.Vib.Pinned.Net
