import Order.BlockBands
import Order.BlockBox

/-! Indexing the same square on two tori. The origin of the square
can be chosen independently on either side of the comparison. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {D : Finset Lattice} {M N : ℕ}

def number (D : Finset Lattice) (h : D.Nonempty) (v : Lattice) : Fin D.card :=
  if m : v ∈ D then D.equivFin ⟨v,m⟩ else ⟨0,card_pos.mpr h⟩

def Fits (D : Finset Lattice) (M : ℕ) :=
  ∀ v ∈ D, ∀ w ∈ D, v.1-w.1 < M ∧ w.1-v.1 < M ∧ v.2-w.2 < M ∧ w.2-v.2 < M

lemma square_fits {n : ℕ} (hn : n ≤ M) : Fits (square n) M := by
  intro v hv w hw
  simp only [square,mem_product,mem_Ico] at hv hw
  omega

def placement (hm : 0 < M) (fit : Fits D M) (i : Sites M) : Fin D.card ↪ Sites M where
  toFun j := translation hm (point D j) i
  inj' := by
    intro v w eq
    obtain ⟨a,b,c,d⟩ := fit _ (point_mem D v) _ (point_mem D w)
    exact D.equivFin.symm.injective (Subtype.ext (Mod.local_inj hm i a b c d eq))

lemma place (hm : 0 < M) (fit : Fits D M) (i : Sites M) (h : D.Nonempty)
    {v} (m : v ∈ D) :
    placement hm fit i (number D h v) = translation hm v i := by
  simp [placement,number,m,point]

def Covers (S : Finset Lattice) (f : Lattice → Fin N) (r : Fin N ↪ Sites M) (i : Sites M) :=
  ∀ v ∈ S, ∀ u : Field M, u (r (f v)) = periodic u i v

lemma covers (hm : 0 < M) (fit : Fits D M) (i : Sites M) (h : D.Nonempty) :
    Covers D (number D h) (placement hm fit i) i :=
  fun _ m u => by rw [place _ _ _ _ m,reindex hm]

lemma Covers.mono {S : Finset Lattice} {f : Lattice → Fin N} {r : Fin N ↪ Sites M} {i : Sites M}
    (t : Covers D f r i) (s : S ⊆ D) : Covers S f r i := fun v hv => t v (s hv)

lemma Covers.evaluate_field {f : Lattice → Fin N} {r : Fin N ↪ Sites M} {i : Sites M}
    (t : Covers D f r i) (w : Vec (Mod.dim M)) :
    ∀ v ∈ D, field f (evaluate (Mod.embed r) w) v = periodic ((Mod.pack M).symm w) i v := by
  intro v hv
  ext j
  rw [field_apply,evaluate_apply,Mod.axis_value,t _ hv ((Mod.pack M).symm w)]

lemma Covers.adjacent {f : Lattice → Fin N} {r : Fin N ↪ Sites M} {i : Sites M}
    (t : Covers D f r i) :
    Mod.Adjacent r (chartSite D f) (chartEdge D) := by
  have h := (Nat.zero_le _).trans_lt i.1.isLt
  apply region_adjacent h D f r i
  intro v m
  by_contra ne
  let u : Field M := fun j => if j = r (f v) then !₂[1,0] else 0
  have e := t _ m u
  rw [reindex h] at e
  have q := congrArg (fun x : Plane => x 0) e
  simp [u,Ne.symm ne] at q

end Orient.Vib.Block
