import Order.TraceResolution

/-! Enlargements of the common square. Each can be covered by four
translates of the original square, including along its boundary. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

def enlarged (n a : ℕ) : Finset Lattice :=
  Ico (-(a:ℤ)) (n+a) ×ˢ Ico (-(a:ℤ)) (n+a)

def corners (a : ℕ) : Finset Lattice :=
  {-(a:ℤ), (a:ℤ)} ×ˢ {-(a:ℤ),(a:ℤ)}

def corner (_n a : ℕ) (i : Lattice) : Lattice :=
  (if i.1 < a then -(a:ℤ) else a, if i.2 < a then -(a:ℤ) else a)

lemma corner_mem (n a : ℕ) (i : Lattice) : corner n a i ∈ corners a := by
  unfold corner corners
  split_ifs <;> simp

lemma corner_count (a : ℕ) : (corners a).card ≤ 4 := by
  have b : (Finset.card {-(a:ℤ),(a:ℤ)}) ≤ 2 := card_le_two
  exact (card_product ..).le.trans (Nat.mul_le_mul b b)

variable {a n M N : ℕ}

lemma covers_point (h : 2*a ≤ n) {i} (m : i ∈ enlarged n a) :
    i - corner n a i ∈ square n := by
  simp only [enlarged,mem_product,mem_Ico] at m
  simp only [corner,square,mem_product,mem_Ico,Prod.fst_sub,Prod.snd_sub]
  split_ifs <;> omega

lemma covers_box {c : Lattice} (b : c ∈ corners a) {i} (m : i ∈ square n) :
    c+i ∈ enlarged n a := by
  simp only [corners,mem_product,mem_insert,mem_singleton] at b
  simp only [square,mem_product,mem_Ico] at m
  simp only [enlarged,mem_product,mem_Ico,Prod.fst_add,Prod.snd_add]
  omega

lemma enlarged_card (n a : ℕ) : (enlarged n a).card = (n+2*a)^2 := by
  rw [enlarged,card_product,Int.card_Ico,pow_two]
  congr 1 <;> omega

lemma enlarged_fits (h : n+2*a ≤ M) : Fits (enlarged n a) M := by
  intro v hv w hw
  simp only [enlarged,mem_product,mem_Ico] at hv hw
  omega

lemma enlarge {a b : ℕ} (h : a ≤ b) : enlarged n a ⊆ enlarged n b := by
  intro i m
  simp only [enlarged,mem_product,mem_Ico] at m ⊢
  omega

def shifted (f : Lattice → Fin N) (b : Lattice) (v : Lattice) := f (b+v)

lemma Covers.shift {f : Lattice → Fin N} {r : Fin N ↪ Sites M} {i : Sites M}
    (t : Covers (enlarged n a) f r i) {b} (m : b ∈ corners a) (hm : 0 < M) :
    Covers (square n) (shifted f b) r (translation hm b i) := by
  intro j hj u
  exact (t _ (covers_box m hj) u).trans (periodic_comp u i _ _)

def slot (D : Finset Lattice) (i : Fin (D.card*2)) :=
  (point D (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)

lemma slot_mem (D : Finset Lattice) (i : Fin (D.card*2)) : (slot D i).1 ∈ D := point_mem _ _

def coord (D : Finset Lattice) (f : Lattice → Fin N) (i : Fin (D.card*2)) :=
  Mod.axis (f (slot D i).1) (slot D i).2

def sliceDir (M a : ℕ) (f : Lattice → Fin N) (j : ℕ)
    (i : Fin ((enlarged (patchSize M) a).card*2)) :=
  let u := slot (enlarged (patchSize M) a) i
  let b := corner (patchSize M) a u.1
  direction M (shifted f b) j (u.1-b) u.2

end Orient.Vib.Block
