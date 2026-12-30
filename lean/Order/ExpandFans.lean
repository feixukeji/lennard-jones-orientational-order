import Order.MeanGeometry
import Orient.Rec.Period

/-! Give every fixed vertex with a full star its own fan. In the
enlarged record only a specified subset of the fan vertices can move.
The partition changes no point of the physical configuration. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

variable {b : Record} {p : Period} {y : b.Space} {l q η R : ℝ}

structure Extension (b : Record) (p : Period) (y : b.Space) (l q : ℝ) where
  layout : Record
  map : Fin b.free ↪ Fin layout.free
  positions : ∀ i, layout.lift (map i) = y i
  same : layout.placed p layout.lift = b.placed p y
  count : (layout.placed p layout.lift).card = layout.fixed + layout.free
  fixed : layout.K = univ.image (fun i => p.wrap (layout.pin i))
  good : ∀ j, Good l q (lifted b p y) (p.wrap (layout.lift j))
  bad : ∀ z ∈ layout.K, (z,∅) ∈ b.placed p y ∧ ¬ Good l q (lifted b p y) z

theorem expand_fans (count : (b.placed p y).card = b.fixed+b.free)
    (good : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) :
    Nonempty (Extension b p y l q) := by
  let X := b.pos y
  let G := (univ : Finset (Root.Labels b)).filter fun i =>
    Good l q (lifted b p y) (p.wrap (X i))
  let U : Fin G.card → Plane := fun i => X (G.equivFin.symm i).val
  let V : Fin Gᶜ.card → Plane := fun i => X (Gᶜ.equivFin.symm i).val
  let r : Record := ⟨[],univ.image (fun i => p.wrap (V i)),Gᶜ.card,G.card,V,U,∅⟩
  have mem (i : Fin b.free) : Sum.inr i ∈ G := mem_filter.mpr ⟨mem_univ _,good i⟩
  let embed : Fin b.free ↪ Fin G.card :=
    ⟨fun i => G.equivFin ⟨Sum.inr i,mem i⟩,fun _ _ e =>
      Sum.inr.inj (congrArg Subtype.val (G.equivFin.injective e))⟩
  have im (S : Finset (Root.Labels b)) :
      univ.image (fun i => (p.wrap (X (S.equivFin.symm i).val),(∅:Bits))) =
        S.image (vertex b p y) := by
    ext z
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,(S.equivFin.symm i).property,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨S.equivFin ⟨i,hi⟩,mem_univ _,by simp [vertex,X]⟩
  have eq : r.placed p r.lift = b.placed p y := by
    change univ.image (fun i => (p.wrap (V i),(∅:Bits))) ∪
      univ.image (fun i => (p.wrap (U i),(∅:Bits))) = _
    unfold V U
    rw [im,im,← image_union,show Gᶜ ∪ G = univ by ext; simp; exact or_iff_not_imp_left.mpr not_not.mp,← vertices_eq]
  refine ⟨⟨r,embed,?_,eq,?_,rfl,?_,?_⟩⟩
  · intro i
    change X (G.equivFin.symm (G.equivFin ⟨Sum.inr i,mem i⟩)).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [eq,count]
    have card := card_add_card_compl G
    simp only [Fintype.card_sum,Fintype.card_fin] at card
    exact card.symm.trans (add_comm _ _)
  · intro j
    exact (mem_filter.mp (G.equivFin.symm j).property).2
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  refine ⟨?_,fun h => (mem_compl.mp (Gᶜ.equivFin.symm j).property) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [vertices_eq]
  exact mem_image.mpr ⟨_,mem_univ (Gᶜ.equivFin.symm j).val,rfl⟩

namespace Extension
variable (e : Extension b p y l q)

def active := univ.image e.map

lemma fans (he : 0 < η) (sep : separated p η (b.placed p y)) :
    ∃ f : Fans e.layout p e.layout.lift l, ∃ g : MovingFrame f,
      g.twist = f.rotation g.angle ∧ ∀ j, (f j).tolerance ≤ q := by
  have good (j) : Good l q (lifted e.layout p e.layout.lift) (p.wrap (e.layout.lift j)) := by
    rw [lifted,e.same]
    exact e.good j
  choose f small using fun j => Fan.of_good (good j)
  have labels := Fans.labels he e.count (by rw [e.same]; exact sep)
  exact ⟨f,⟨labels,0,Fans.rotation f 0⟩,rfl,small⟩

lemma pin_distance (h : ∀ i, ∀ z ∈ b.placed p y, sepDist p z.1 (y i) ≤ R →
    Good l q (lifted b p y) z.1) (i : Fin e.layout.free) (m : i ∈ e.active)
    (z : Plane) (hz : z ∈ e.layout.K) : R < sepDist p (e.layout.lift i) z := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  rw [e.positions,p.sep_symm]
  exact lt_of_not_ge fun le => (e.bad z hz).2 (h j (z,∅) (e.bad z hz).1 le)

end Extension
end Orient.Vib.Pinned
