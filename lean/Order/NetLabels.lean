import Order.AcrossHoles

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma has_label (i : Fin G.ext.layout.free) :
    ∃ j : b.Label, p.wrap (G.ext.layout.lift i) = p.wrap (b.pos y j) := by
  have mem := placed_mem (b := G.ext.layout) (p := p) (y := G.ext.layout.lift) i
  rw [G.ext.same,vertices_eq] at mem
  obtain ⟨j,_,hj⟩ := mem_image.mp mem
  exact ⟨j,congrArg Prod.fst hj.symm⟩

def label (i : Fin G.ext.layout.free) := (G.has_label i).choose

lemma label_injective : Function.Injective G.label := by
  intro i j eq
  apply G.frame.labels.sep i j 0
  rw [p.shift_zero,add_zero]
  exact (G.has_label i).choose_spec.trans
    ((congrArg (fun k => p.wrap (b.pos y k)) eq).trans (G.has_label j).choose_spec.symm)

lemma label_map (card : (b.placed p y).card = b.fixed+b.free) (i : Fin b.free) :
    G.label (G.ext.map i) = Sum.inr i := by
  have pos := (G.has_label (G.ext.map i)).choose_spec
  exact labels_injective card (Prod.ext (pos.symm.trans (congrArg p.wrap (G.ext.positions i))) rfl)

lemma lift_value (card : (b.placed p y).card = b.fixed+b.free) (u : b.Space)
    (i : Fin G.ext.layout.free) : G.lift u i = value b u (G.label i) := by
  cases h : G.label i with
  | inl j =>
    apply G.at_pin
    intro mem
    obtain ⟨k,_,rfl⟩ := mem_image.mp mem
    rw [G.label_map card] at h
    contradiction
  | inr j =>
    have eq := G.label_injective (h.trans (G.label_map card j).symm)
    rw [eq]
    exact G.at_map u j

lemma displaced (card : (b.placed p y).card = b.fixed+b.free) (x : b.Space)
    {z : Plane} {i : Fin G.ext.layout.free} (h : p.wrap z = p.wrap (G.ext.layout.lift i)) :
    Root.displace p b y x z = z + G.lift (x-y) i := by
  have eq : p.wrap z = p.wrap (b.pos y (G.label i)) := h.trans (G.has_label i).choose_spec
  have mem : ∃ j, p.wrap (b.pos y j) = p.wrap z := ⟨G.label i,eq.symm⟩
  have same : mem.choose = G.label i :=
    labels_injective card (Prod.ext (mem.choose_spec.trans eq) rfl)
  rw [Root.displace,dite_eq_left mem,same,G.lift_value card]
  cases G.label i <;> simp [Record.pos,value]

end Orient.Vib.Pinned.Net
