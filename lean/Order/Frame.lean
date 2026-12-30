import Order.FieldCut
import Order.FarForce

/-! A common interior for the finite-range terms. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol

structure Frame (D : Finset Lattice) (M : ℕ) where
  base : Sites M
  fit : Fits D M

variable {D : Finset Lattice} {M : ℕ} {R : ℝ}

def interior (D : Finset Lattice) (R : ℝ) :=
  D.filter fun v => ∀ b : Lattice, distance 0 b ≤ R → v+b ∈ D

def Protected (D : Finset Lattice) (R : ℝ) (ζ : Lattice → ℝ) :=
  ∀ v, ζ v ≠ 0 → ∀ w, distance v w ≤ 2*R → w ∈ D

namespace Frame

variable (p : Frame D M)

include p in
lemma pos : 0 < M := Nat.zero_lt_of_lt p.base.1.isLt

def atSite (v : Lattice) := translation p.pos v p.base

def lift (ζ : Lattice → ℝ) := pull p.pos p.base D ζ

lemma shift (v b : Lattice) :
    translation p.pos b (p.atSite v) = p.atSite (v+b) :=
  ((torus p.pos 0).shift v b p.base).symm

lemma inj : Set.InjOn p.atSite ↑D := by
  intro v hv u hu e
  obtain ⟨a,b,c,d⟩ := p.fit v hv u hu
  exact Mod.local_inj p.pos p.base a b c d e

lemma inj_inner : Set.InjOn p.atSite ↑(interior D R) :=
  p.inj.mono (coe_subset.mpr (filter_subset ..))

lemma read (ζ : Lattice → ℝ) (v) (hv : v ∈ D) : p.lift ζ (p.atSite v) = ζ v := by
  unfold lift pull atSite
  rw [sum_eq_single_of_mem v hv,ite_eq_left rfl]
  exact fun u hu ne => ite_eq_right fun eq => ne (p.inj hu hv eq)

lemma support {ζ : Lattice → ℝ} (i : Sites M) (n : p.lift ζ i ≠ 0) :
    ∃ v ∈ D, p.atSite v = i ∧ ζ v ≠ 0 := by
  unfold lift pull at n
  obtain ⟨v,hv,ne⟩ := exists_ne_zero_of_sum_ne_zero n
  split at ne
  next eq => exact ⟨v,hv,eq,ne⟩
  contradiction

lemma root {ζ : Lattice → ℝ} (h : Protected D R ζ) (i : Sites M)
    {v : Lattice} (hv : distance 0 v ≤ R)
    (nz : p.lift ζ (translation p.pos v i) ≠ 0) :
    i ∈ (interior D R).image p.atSite := by
  obtain ⟨u,_,e,q⟩ := p.support _ nz
  have rn : 0 ≤ R := (abs_nonneg _).trans ((le_max_left _ _).trans hv)
  have z : p.atSite (u-v) = i := by
    apply (translation p.pos v).injective
    rw [p.shift,sub_add_cancel,e]
  have t (b : Lattice) (hb : distance 0 b ≤ R) : u-v+b ∈ D := by
    apply h u q
    simp only [distance,max_le_iff,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,Int.cast_add,Int.cast_sub] at hv hb ⊢
    constructor <;> constructor <;> linarith
  exact mem_image.mpr ⟨u-v,mem_filter.mpr ⟨by simpa using t 0 (by simpa [distance]),t⟩,z⟩

end Frame
end Orient.Vib.Block
