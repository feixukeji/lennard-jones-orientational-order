import Order.NormalizeTrace
import Order.BlockGrid

/-! A multiscale cover by translations of whole lattice squares.
At a given scale we use all admissible roots and all six first spokes.
A larger square replaces equal fractions of its translated children.
The uncovered fraction is confined to a band of depths. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete Block

def step16 (k : ℕ) (v : Lattice) := (16^k:ℕ) • v

def fringeAt (A d : ℝ) (k : ℕ) :=
  (k = 0 ∨ A*16^k ≤ d) ∧ d < (A+4)*16^(k+1)

lemma step16_size {v : Lattice} (hv : v ∈ Block.square 16) (k : ℕ) :
    hex (step16 k v) ≤ 2*16^(k+1) := by
  have h : hex v ≤ 32 := by
    simp only [Block.square,mem_product,mem_Ico] at hv
    simp only [hex,rad]
    omega
  have scale (n : ℕ) : hex (n • v) ≤ n*32 := by
    induction n with
    | zero => simp [hex,rad]
    | succ n ih =>
      rw [succ_nsmul,Nat.succ_mul]
      exact (Rec.Fibre.hex_add _ _).trans (Nat.add_le_add ih h)
  exact (scale _).trans_eq (by rw [pow_succ]; ring)

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def eligible (A : ℝ) (k : ℕ) :=
  univ.filter fun s : G.Sites =>
    s.1 ∈ G.ext.active ∧ (k = 0 ∨ A*16^k ≤ G.distance s)

def fringe (A : ℝ) (k : ℕ) :=
  (G.eligible A k).filter fun s => G.distance s < (A+4)*16^(k+1)

lemma fringe_iff (A : ℝ) (k : ℕ) (s : G.Sites) :
    s ∈ G.fringe A k ↔ s.1 ∈ G.ext.active ∧ fringeAt A (G.distance s) k := by
  simp only [fringe,eligible,mem_filter,mem_univ,true_and,fringeAt,and_assoc]

def tileValue (X : G.Sites → ℝ) (k : ℕ) (s : G.Sites) :=
  (∑ w ∈ Block.square (16^k), X (move G.frame w s)) / ((16:ℝ)^k)^2

def scaleSum (X : G.Sites → ℝ) (A : ℝ) (k : ℕ) :=
  ∑ s ∈ G.eligible A k, G.tileValue X k s

def scaleBill (A : ℝ) (β : ℕ → ℝ) (k : ℕ) := ∑ _ ∈ G.fringe A k, β k

lemma tile_zero (X : G.Sites → ℝ) (s : G.Sites) : G.tileValue X 0 s = X s := by
  have h : Block.square 1 = {0} := by
    ext z
    simp only [Block.square,mem_product,mem_Ico,mem_singleton,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
    omega
  simp [tileValue,h,move_zero]

lemma scale_zero (X : G.Sites → ℝ) (A : ℝ) :
    G.scaleSum X A 0 = ∑ i : Fin b.free, ∑ k : Fin 6, X (G.ext.map i,k) := by
  rw [scaleSum,show G.eligible A 0 = G.ext.active ×ˢ univ by
    ext s; simp [eligible],sum_product,Extension.active,sum_image G.ext.map.injective.injOn]
  simp only [tile_zero]

end Net
end Orient.Vib.Pinned
