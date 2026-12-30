import Order.PixelTrace

/-! Translate a square to the interior of a square sixteen times as
wide. All observations with support radius four times the original
side fit in the interior square of a comparison chart. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block

def wideSide (k : ℕ) := 16^(k+2)
def inset (k : ℕ) : Lattice := (6*(16:ℤ)^k,6*(16:ℤ)^k)

lemma wide_scale (k : ℕ) : patchSize (wideSide k) = 16*(16:ℕ)^k := by
  rw [wideSide,scale_exact (k+1),pow_succ']

lemma wide_side (k : ℕ) : wideSide k = 256*16^k := by
  rw [wideSide,pow_add,pow_two]
  ring

lemma wide_ge (k : ℕ) : 16 ≤ wideSide k := by
  have h : 1 ≤ (16:ℕ)^k := one_le_pow₀ (by decide)
  rw [wide_side]
  omega

lemma inset_size (k : ℕ) : hex (inset k) ≤ 12*(16:ℕ)^k := by
  have e : (16:ℤ)^k = ↑((16:ℕ)^k) := by push_cast; rfl
  simp only [inset,hex,rad,e]
  omega

lemma wide_mem {k : ℕ} {w u : Lattice} (hw : w ∈ Block.square (16^k))
    (hu : hex u ≤ 4*16^k) :
    inset k+w+u ∈ Block.square (patchSize (wideSide k)) := by
  have e : (16:ℤ)^k = ↑((16:ℕ)^k) := by push_cast; rfl
  rw [wide_scale]
  simp only [Block.square,mem_product,mem_Ico,inset,Prod.fst_add,Prod.snd_add,e] at hw ⊢
  unfold hex rad at hu
  omega

variable {b : Record} {p : Period} {y : b.Space} {l q A : ℝ} (G : Net b p y l q)
    {s : G.Sites} {k : ℕ}

def originAt (k : ℕ) (s : G.Sites) := (move G.frame (inset k)).symm s

def tileSet (k : ℕ) (s : G.Sites) := (Block.square (16^k)).image fun w => move G.frame w s

lemma wide_step (op : G.openAt (G.originAt k s) (wideSide k)) {w v : Lattice}
    (hw : w ∈ Block.square (16^k)) (hv : hex v ≤ 4*16^k) :
    move G.frame v (move G.frame w s) =
      move G.frame (inset k+w+v) (G.originAt k s) := by
  have zero : hex (0:Lattice) ≤ 4*16^k := Nat.zero_le _
  have fit : 2*patchSize (wideSide k) ≤ wideSide k := by rw [wide_scale,wide_side]; omega
  have hit : hex (inset k+w) ≤ wideSide k :=
    Rec.Fibre.in_ball.mp (square_in_ball fit (by simpa using wide_mem hw zero))
  have start : hex (inset k) ≤ wideSide k := by rw [wide_side]; exact (inset_size k).trans (by omega)
  have stop := Rec.Fibre.in_ball.mp (square_in_ball fit (wide_mem hw hv))
  have first := (op.1.1 _ _ start hit).1
  have second := (op.1.1 _ _ hit stop).1
  rw [add_sub_cancel_left,show move G.frame (inset k) (G.originAt k s) = s from
    Equiv.apply_symm_apply ..] at first
  rw [add_sub_cancel_left,← first] at second
  exact second

lemma tile_depth (hl : 0 < l) (pin : b.K.Nonempty)
    (ha : 50000 ≤ A) (hs : s ∈ G.fringe A k) (hk : k ≠ 0)
    {e : G.Sites} (he : e ∈ G.tileSet k s) : (16:ℝ)^k ≤ G.distance e := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  have len : (hex w:ℝ) ≤ 2*(16:ℝ)^k := by
    exact_mod_cast Rec.Fibre.in_ball.mp (square_in_ball (le_refl (2*16^k)) hw)
  have deep := ((G.fringe_iff A k s).mp hs).2.1.resolve_left hk
  linarith only [deep,mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 16^k),
    len,(abs_le.mp (G.distance_gap hl pin s w)).1,show (0:ℝ) ≤ 16^k by positivity]

lemma wide_open (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (card : (b.placed p y).card = b.fixed+b.free)
    (ha : 50000 ≤ A) (hs : s ∈ G.fringe A k) (hk : k ≠ 0) :
    G.openAt (G.originAt k s) (wideSide k) ∧ G.distance (G.originAt k s) ≤ A*wideSide k := by
  have move := abs_le.mp (G.distance_gap hl pin (G.originAt k s) (inset k))
  rw [show Pinned.move G.frame (inset k) (G.originAt k s) = s from Equiv.apply_symm_apply ..] at move
  have len : (hex (inset k):ℝ) ≤ 12*16^k := by exact_mod_cast inset_size k
  obtain ⟨_,lo,hi⟩ := (G.fringe_iff A k s).mp hs
  have large := mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 16^k)
  have span : (wideSide k:ℝ) = 256*16^k := by rw [wide_side]; push_cast; rfl
  rw [pow_succ] at hi
  refine ⟨G.open_of_depth hl hq tc fixed pin card (by have := wide_ge k; omega) ?_,?_⟩
  · rw [span]
    linarith only [move.2,len,lo.resolve_left hk,large,show (0:ℝ) ≤ 16^k by positivity]
  rw [span]
  linarith only [move.1,len,hi,large,show (0:ℝ) ≤ 16^k by positivity]

end Orient.Vib.Pinned.Net
