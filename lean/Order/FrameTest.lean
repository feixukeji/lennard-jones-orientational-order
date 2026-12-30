import Order.ReadInterior
import Order.CoordAtom

/-! The same coordinate list reconstructs a vector supported in either
torus. Multiplying the list before reconstruction implements the cutoff. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {D : Finset Lattice} {M : ℕ}

abbrev Index (D : Finset Lattice) := Fin (D.card*2)

def components (D : Finset Lattice) (P : Patch) (j : Index D) :=
  P (slot D j).1 (slot D j).2

def cutoff (D : Finset Lattice) (ζ : Lattice → ℝ) (j : Index D) :=
  ζ (slot D j).1

namespace Frame

variable (p : Frame D M)

def site (j : Index D) := p.atSite (slot D j).1

def basis (j : Index D) := Mod.atom (p.site j) (unitPlane (slot D j).2)

def vector (u : Index D → ℝ) := ∑ j, u j • p.basis j

def extend (P : Patch) := p.vector (components D P)

lemma extend_on (P : Patch) {v} (hv : v ∈ D) : p.extend P (p.atSite v) = P v :=
  (slots_field p.pos p.base D p.fit P).1 v hv

lemma extend_off (P : Patch) {i : Sites M} (h : ∀ v ∈ D, p.atSite v ≠ i) :
    p.extend P i = 0 := (slots_field p.pos p.base D p.fit P).2 i h

lemma at_slot (P : Patch) (j : Index D) :
    p.extend P (p.site j) (slot D j).2 = components D P j := by
  rw [site,p.extend_on P (slot_mem D j)]
  rfl

lemma vec_cut (ζ : Lattice → ℝ) (u : Index D → ℝ) :
    p.vector (cutoff D ζ * u) = p.lift ζ • p.vector u := by
  unfold vector
  rw [Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  ext1 i
  have s : p.lift ζ (p.site j) = cutoff D ζ j := p.read ζ _ (slot_mem _ _)
  by_cases b : i = p.site j
  · simp [Pi.smul_apply',b,s,mul_smul]
  simp [Pi.smul_apply',basis,Mod.atom,b]

lemma vec_test (ζ : Lattice → ℝ) (u : Index D → ℝ) :
    p.vector (fun j => cutoff D ζ j ^ 2 * u j) = p.lift ζ • p.lift ζ • p.vector u := by
  rw [← p.vec_cut,← p.vec_cut]
  congr 1
  ext j
  simp only [Pi.mul_apply,pow_two,mul_assoc]

lemma sum_test (ζ : Lattice → ℝ) (u : Index D → ℝ) (F : Field M →L[ℝ] ℝ) :
    ∑ j, cutoff D ζ j^2 * (u j * F (p.basis j)) = F (p.lift ζ • p.lift ζ • p.vector u) := by
  rw [← p.vec_test]
  simp only [vector,map_sum,map_smul,smul_eq_mul,mul_assoc]

lemma supported_test (ζ : Lattice → ℝ) (W : Field M) :
    p.Supported ζ (p.lift ζ • p.lift ζ • W) := by
  intro j z
  simp [Pi.smul_apply',z]

lemma twice : Mod.Twice p.site := by
  obtain ⟨e,he⟩ := slot_equiv D
  intro i
  refine (card_le_card_of_injOn (t := univ) (fun j => (e j).2)
    (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro j hj k hk same
  have eq := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
  simp only [site,← he] at eq
  exact e.injective (Prod.ext (Subtype.ext (p.inj (e j).1.property (e k).1.property eq)) same)

end Frame
end Orient.Vib.Block
