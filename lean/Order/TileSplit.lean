import Order.TileScale

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

theorem tile_sum (k : ℕ) (Y : Lattice → ℝ) :
    ∑ v ∈ Block.square 16, ∑ w ∈ Block.square (16^k), Y (step16 k v+w) =
      ∑ z ∈ Block.square (16^(k+1)), Y z := by
  let n : ℤ := ↑(16^k : ℕ)
  have hn : 0 < n := by unfold n; positivity
  have side : ((16^(k+1) : ℕ) : ℤ) = 16*n := by
    rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]
  let coarse (z : Lattice) : Lattice := (z.1/n,z.2/n)
  have inside (z : Lattice) :
      z ∈ Block.square (16^(k+1)) ↔ coarse z ∈ Block.square 16 := by
    simp only [Block.square,mem_product,mem_Ico,coarse,side,Nat.cast_ofNat,
      Int.le_ediv_iff_mul_le hn,Int.ediv_lt_iff_lt_mul hn,zero_mul]
  have place (v w : Lattice) : step16 k v+w = (n*v.1+w.1,n*v.2+w.2) := by
    apply Prod.ext <;>
      simp only [step16,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;>
      rw [nsmul_eq_mul]
  have recover (v w : Lattice) (hw : w ∈ Block.square (16^k)) :
      coarse (step16 k v+w) = v := by
    have div (i j : ℤ) (hj : 0 ≤ j ∧ j < n) : (n*i+j)/n = i := by
      rw [add_comm,Int.add_mul_ediv_left _ _ hn.ne',Int.ediv_eq_zero_of_lt hj.1 hj.2,zero_add]
    rw [Block.square,mem_product,mem_Ico,mem_Ico] at hw
    rw [place]
    exact Prod.ext (div v.1 w.1 hw.1) (div v.2 w.2 hw.2)
  rw [← sum_product']
  refine sum_bij (fun t _ => step16 k t.1 + t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨hv,hw⟩ := mem_product.mp ht
    rw [inside,recover _ _ hw]
    exact hv
  · rintro ⟨v,w⟩ h ⟨v',w'⟩ h' eq
    change step16 k v+w = step16 k v'+w' at eq
    have same := congrArg coarse eq
    rw [recover v w (mem_product.mp h).2,recover v' w' (mem_product.mp h').2] at same
    subst v'
    exact Prod.ext rfl (add_left_cancel eq)
  intro z hz
  refine ⟨(coarse z,(z.1%n,z.2%n)),mem_product.mpr ⟨(inside z).mp hz,?_⟩,?_⟩
  · rw [Block.square,mem_product,mem_Ico,mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩,
      Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩
  rw [place]
  exact Prod.ext (Int.mul_ediv_add_emod _ _) (Int.mul_ediv_add_emod _ _)

theorem Net.tile_split {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    (X : G.Sites → ℝ) (k : ℕ) (s : G.Sites)
    (flat : FlatAt G.frame (3*16^(k+1)) s) :
    ∑ v ∈ Block.square 16, G.tileValue X k (move G.frame (step16 k v) s) =
      256 * G.tileValue X (k+1) s := by
  have combine : (∑ v ∈ Block.square 16, ∑ w ∈ Block.square (16^k),
      X (move G.frame w (move G.frame (step16 k v) s))) =
      ∑ z ∈ Block.square (16^(k+1)), X (move G.frame z s) := by
    rw [← tile_sum k (fun z => X (move G.frame z s))]
    refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
    have start := step16_size hv k
    have len : hex w ≤ 2*16^k := by
      simp only [Block.square,mem_product,mem_Ico] at hw
      unfold hex rad
      omega
    have stop : hex (step16 k v+w) ≤ 3*16^(k+1) := by
      refine (Rec.Fibre.hex_add _ _).trans ?_
      rw [pow_succ] at start ⊢
      omega
    have eq := (flat (step16 k v) _ (by omega) stop).1
    rw [add_sub_cancel_left] at eq
    exact congrArg X eq
  unfold tileValue
  rw [← sum_div,combine,pow_succ (16:ℝ),mul_pow,show (16:ℝ)^2 = 256 by norm_num,
    ← div_div,mul_div_cancel₀ _ (by norm_num)]

end Orient.Vib.Pinned
