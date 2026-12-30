import Order.IndexWalls
import Order.WallIndex

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma moved_lift (old : (b.placed p b.lift).card = b.fixed+b.free)
    (card : (b.placed p y).card = b.fixed+b.free)
    {z : Plane} (hz : z ∈ support p (b.placed p b.lift)) {i : Fin G.ext.layout.free}
    (hit : p.wrap (Code.moved p b y z) = p.wrap (G.ext.layout.lift i)) (x : b.Space) :
    Code.moved p b x z = Code.moved p b y z + G.lift (x-y) i := by
  rw [← Record.range_copies] at hz
  obtain ⟨⟨j, v⟩, rfl⟩ := hz
  rw [← G.displaced card x hit, Rec.Fibre.moved_copy old, Rec.Fibre.moved_copy old]
  exact (Root.displace_at card x j v).symm

lemma support_of_wrap (z : Plane) {i : Fin G.ext.layout.free}
    (hit : p.wrap z = p.wrap (G.ext.layout.lift i)) :
    z ∈ support p (b.placed p y) := by
  obtain ⟨v, hv⟩ := (p.wrap_spec z).2
  obtain ⟨u, hu⟩ := (p.wrap_spec (b.pos y (G.label i))).2
  have eq : z = b.pos y (G.label i) + p.shift (v-u) := by
    rw [p.shift_sub, hu, hv, hit, G.label_pos]
    abel
  rw [eq]
  exact Root.vertex_shift b p y (G.label i) (v-u)

end Orient.Vib.Pinned.Net
