import Order.WedgeFlow

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Wedge
open Concrete

def gridL (x d u : Lattice) (j i : ℕ) :=
  x + ((j:ℤ)-i) • d - (i:ℤ) • u

def gridOK (d u : Lattice) :=
  (∃ k, d = eu k) ∧ (∃ k, -u = eu k) ∧
    Function.Injective (fun w : ℕ × ℕ => gridL 0 d u w.1 w.2)

lemma axis_choice (d : Lattice)
    (h : d = (1,0) ∨ d = (-1,0) ∨ d = (0,1) ∨ d = (0,-1)) :
    ∃ a c, d = a-c ∧ gridOK a c ∧ gridOK c a := by
  have axes : (gridOK (eu 1) (eu 2) ∧ gridOK (eu 2) (eu 1)) ∧
      (gridOK (eu 0) (eu 5) ∧ gridOK (eu 5) (eu 0)) := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    all_goals
      refine ⟨⟨_,rfl⟩,⟨_,(Rec.Fibre.opposite _).symm⟩,?_⟩
      rintro ⟨j,i⟩ ⟨k,l⟩ eq
      simp [gridL,Prod.ext_iff,eu] at eq ⊢
      omega
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨eu 1,eu 2,by decide,axes.1⟩
  · exact ⟨eu 2,eu 1,by decide,axes.1.2,axes.1.1⟩
  · exact ⟨eu 0,eu 5,by decide,axes.2⟩
  · exact ⟨eu 5,eu 0,by decide,axes.2.2,axes.2.1⟩

lemma gridL_inside {d u : Lattice} (ok : gridOK d u) (x : Lattice)
    {j i : ℕ} (h : i ≤ j) : hex (gridL x d u j i) ≤ hex x + j := by
  have walk (z v : Lattice) (hv : hex v = 1) (k : ℕ) :
      hex (z + k • v) ≤ hex z + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc,Nat.add_succ]
      exact (Rec.Fibre.hex_add _ _).trans (Nat.add_le_add ih hv.le)
  rw [gridL,← Nat.cast_sub h,sub_eq_add_neg,← smul_neg,natCast_zsmul,natCast_zsmul]
  refine (walk _ (-u) (Rigid.hex_one.mpr ok.2.1) i).trans ?_
  exact (Nat.add_le_add (walk x d (Rigid.hex_one.mpr ok.1) (j-i)) le_rfl).trans_eq
    (by rw [Nat.add_assoc,Nat.sub_add_cancel h])

end Orient.Vib.Wedge
