import Order.SquarePair

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Concrete

theorem window_loss {a c : Lattice} {s n : ℕ} (sub : fitsSquare a s c n)
    (P : Patch) (B : Rigid.Op) :
    sumFaces s (window P a) (loss B) ≤ sumFaces n (window P c) (loss B) := by
  unfold fitsSquare at sub
  let shift (i : ℕ × ℕ) := ((a.1 - c.1).toNat + i.1, (a.2 - c.2).toNat + i.2)
  have cover : (square s).image shift ⊆ square n := by
    apply Finset.image_subset_iff.mpr
    rintro ⟨i, j⟩ h
    rw [index] at h
    simp only [shift, index]
    omega
  have inj : Function.Injective shift := by
    intro i j e
    exact Prod.ext (add_left_cancel (congrArg Prod.fst e)) (add_left_cancel (congrArg Prod.snd e))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [Finset.sum_image inj.injOn]
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  have low : c + lo (shift (i, j)).1 (shift (i, j)).2 = a + lo i j := by
    apply Prod.ext <;> simp only [shift, lo, Prod.fst_add, Prod.snd_add] <;> omega
  have high : c + hi (shift (i, j)).1 (shift (i, j)).2 = a + hi i j := by
    change c + (lo _ _ + (1, 1)) = a + (lo i j + (1, 1))
    rw [← add_assoc, low, add_assoc]
  rw [face_window, face_window, reverse_window, reverse_window, low, high]

theorem gradient_pair {C E ℓ u : ℝ} (hc : 0 < C) (rig : DiscreteRigidity C)
    (he : 0 ≤ E) (hl : 0 < ℓ) (hl' : ℓ ≤ 1) (hu : 0 < u)
    {a b c : Lattice} {s t n : ℕ}
    (fs : fitsSquare a s c n) (ft : fitsSquare b t c n) (hn : 0 < n)
    (hs : u ≤ 500*s) (ht : u ≤ 500*t)
    (P : Patch) (energy : sumFaces n (window (sample P ℓ 0 false) c) Orient.strain ≤ 288*E) :
    u*‖grad P s a-grad P t b‖ ≤ 1000*(1+288*C*E) := by
  let Y := sample P ℓ 0 false
  obtain ⟨θ, hθ⟩ := rig n hn (window Y c)
  let B := Rigid.Q θ
  have total : sumFaces n (window Y c) (loss B) ≤ 288 * C * E := by
    refine (hθ.trans (mul_le_mul_of_nonneg_left energy hc.le)).trans_eq ?_
    ring
  -- Compare both windows to the same rotation from the containing square.
  have one {v : Lattice} {k : ℕ} (f : fitsSquare v k c n) (scale : u ≤ 500 * k) :
      u * ‖grad Y k v - cols B‖ ≤ 500 * (1 + 288 * C * E) := by
    have pos : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e, hu.not_ge] at scale
    have sq := (grad_loss Y pos v B).trans ((window_loss f Y B).trans total)
    rw [← mul_pow] at sq
    refine (mul_le_mul_of_nonneg_right scale (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_of_sq_le_sq (sq.trans ?_) (by positivity)
    linarith only [show 0 ≤ 288 * C * E by positivity, sq_nonneg (288 * C * E)]
  have expand (G : Plane × Plane) : ‖G‖ ≤ ‖mapCols ℓ false G‖ := by
    have le (x : Plane) : ‖x‖ ≤ ‖scaled ℓ false x‖ := by
      rw [scaled_norm hl]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hl).mpr hl')
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (le G.1) (le G.2)
  have idP : P ∘ turn 0 false = P := by funext i; rw [Function.comp_apply, turn_id]
  have mapped (k : ℕ) (v : Lattice) : mapCols ℓ false (grad P k v) = grad Y k v := by
    simpa only [idP] using grad_map P ℓ 0 false k v
  have diff := expand (grad P s a - grad P t b)
  rw [map_sub, mapped, mapped] at diff
  have tri := norm_sub_le_norm_sub_add_norm_sub (grad Y s a) (cols B) (grad Y t b)
  rw [norm_sub_rev (cols B)] at tri
  refine (mul_le_mul_of_nonneg_left (diff.trans tri) hu.le).trans ?_
  rw [mul_add]
  exact (add_le_add (one fs hs) (one ft ht)).trans_eq (by ring)

end Orient.Rec.Fibre.Mesh
