import Order.Collar
import Orient.Vib.Mod.ShortWall

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol Cpl

theorem slot_equiv (D : Finset Lattice) :
    ∃ e : Fin (D.card*2) ≃ (↥D × Fin 2), ∀ i, ((e i).1.val,(e i).2) = slot D i := by
  exact ⟨finProdFinEquiv.symm.trans (Equiv.prodCongr D.equivFin.symm (Equiv.refl (Fin 2))),
    fun _ => rfl⟩

theorem slot_twice {M N : ℕ} {D : Finset Lattice} {f : Lattice → Fin N}
    {r : Fin N ↪ Sites M} {i : Sites M} (fit : Fits D M) (h : Covers D f r i) :
    Mod.Twice (fun j => r (f (slot D j).1)) := by
  have hm : 0 < M := (Nat.zero_le _).trans_lt i.1.isLt
  have place (v : ↥D) : r (f v.val) = translation hm v.val i := by
    by_contra ne
    let u : Field M := fun j => if j = r (f v.val) then !₂[1,0] else 0
    have t := h _ v.property u
    rw [reindex hm] at t
    have test := congrArg (fun x : Plane => x 0) t
    simp [u,Ne.symm ne] at test
  obtain ⟨e,he⟩ := slot_equiv D
  intro site
  simp only [← he,place]
  refine (card_le_card_of_injOn (t := univ) (fun j => (e j).2)
    (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro j hj k hk same
  have eq := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
  obtain ⟨a,b,c,d⟩ := fit _ (e j).1.property _ (e k).1.property
  exact e.injective (Prod.ext (Subtype.ext (Mod.local_inj hm i a b c d eq)) same)

end Orient.Vib.Block
