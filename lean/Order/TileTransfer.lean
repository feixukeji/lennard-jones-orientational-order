import Order.TileSplit
import Order.TileDepth
import Order.TileChange

/-! The sum of the signed errors on small squares can be transferred
to larger squares. The translations are permutations even across seams;
flatness is needed only at the roots of the larger squares. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q A : ℝ} (G : Net b p y l q)

lemma move_depth (hl : 0 < l) (pin : b.K.Nonempty) (s : G.Sites)
    {v : Lattice} (hv : v ∈ Block.square 16) (k : ℕ) :
    |G.distance (move G.frame (step16 k v) s) - G.distance s| ≤ 4*(16:ℝ)^(k+1) := by
  have h : (hex (step16 k v):ℝ) ≤ 2*(16:ℝ)^(k+1) := by exact_mod_cast step16_size hv k
  exact (G.distance_gap hl pin s _).trans (by linarith only [h])

lemma translate_scale (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (card : (b.placed p y).card = b.fixed+b.free) (ha : 150 ≤ A) (k : ℕ)
    {v : Lattice} (hv : v ∈ Block.square 16) :
    let e := move G.frame (step16 k v)
    (∀ i ∈ G.eligible A (k+1), e i ∈ G.eligible A k) ∧
    (∀ i ∈ G.eligible A k, e.symm i ∉ G.eligible A (k+1) → i ∈ G.fringe A k) := by
  intro e
  have ap : 0 < A := by linarith
  have pos : 0 < (16:ℝ)^k := by positivity
  have gap (s) : |G.distance (e s)-G.distance s| ≤ 4*(16:ℝ)^(k+1) :=
    G.move_depth hl pin s hv k
  constructor
  · intro i hi
    have deep := ((mem_filter.mp hi).2.2).resolve_left (Nat.succ_ne_zero k)
    have lower := (abs_le.mp (gap i)).1
    rw [pow_succ] at lower deep
    have g : A*16^k ≤ G.distance (e i) := by
      linarith only [deep,lower,pos,mul_le_mul_of_nonneg_right ha pos.le]
    exact mem_filter.mpr ⟨mem_univ _,G.positive_active hl fixed card _
      (lt_of_lt_of_le (by positivity) g),Or.inr g⟩
  intro i hi outside
  refine mem_filter.mpr ⟨hi,lt_of_not_ge fun large => outside ?_⟩
  have upper := (abs_le.mp (gap (e.symm i))).2
  rw [Equiv.apply_symm_apply] at upper
  have g : A*16^(k+1) ≤ G.distance (e.symm i) := by linarith only [upper,large]
  exact mem_filter.mpr ⟨mem_univ _,G.positive_active hl fixed card _
    (lt_of_lt_of_le (by positivity) g),Or.inr g⟩

lemma transfer_scale (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (card : (b.placed p y).card = b.fixed+b.free) (ha : 150 ≤ A)
    (X : G.Sites → ℝ) (β : ℕ → ℝ) (k : ℕ) (hn : 0 ≤ β k)
    (localEst : ∀ s ∈ G.fringe A k, G.tileValue X k s ≤ β k) :
    G.scaleSum X A k ≤ G.scaleSum X A (k+1) + G.scaleBill A β k := by
  let J := G.eligible A (k+1)
  have flat (s) (hs : s ∈ J) : FlatAt G.frame (3*16^(k+1)) s := by
    have deep := ((mem_filter.mp hs).2.2).resolve_left (Nat.succ_ne_zero k)
    apply (G.depth_chart hl hq tc fixed pin (s := s) (by positivity : 0 < 3*16^(k+1)) ?_).1
    push_cast
    linarith only [deep,mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (16:ℝ)^(k+1))]
  let Y (v : Lattice) (s : G.Sites) := G.tileValue X k (move G.frame (step16 k v) s)
  have each (v) (hv : v ∈ Block.square 16) :
      G.scaleSum X A k ≤ (∑ s ∈ J, Y v s) + G.scaleBill A β k := by
    obtain ⟨inc,inner⟩ := G.translate_scale hl pin fixed card ha k hv
    exact shift_charge _ _ _ _ _ inc inner hn localEst
  have eq (s) (hs : s ∈ J) : (∑ v ∈ Block.square 16, Y v s) = 256*G.tileValue X (k+1) s :=
    G.tile_split X k s (flat s hs)
  have h := sum_le_sum each
  rw [sum_const,sum_add_distrib,sum_comm,sum_congr rfl eq,← mul_sum,sum_const,
    Block.square_card,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (16:ℝ)^2 = 256 by norm_num,← mul_add] at h
  exact le_of_mul_le_mul_left h (by norm_num)

end Orient.Vib.Pinned.Net
