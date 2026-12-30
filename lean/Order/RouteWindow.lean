import Order.StrideBudget

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

theorem window_energy (phys : Bool) (u : b.Space) (I : Finset G.Sites)
    (N : ℕ) (flat : ∀ i ∈ I, FlatAt G.frame N i)
    (w : G.Sites → Lattice) (length : ∀ i ∈ I, hex (w i) ≤ N) :
    (∑ i ∈ I, ‖G.diff phys u i (w i)‖^2) ≤
      (N:ℝ) * (ball N).card * 12 * G.gradient phys u := by
  have grow (v : Lattice) (j : ℕ) :
      hex (pointAt v (j+1)) ≤ hex (pointAt v j) + 1 := by
    rw [increment]
    exact (Rec.Fibre.hex_add _ _).trans_eq (by rw [Rigid.hex_one.mpr ⟨pathDir v j,rfl⟩])
  have upper (v : Lattice) (j : ℕ) : hex (pointAt v j) ≤ j := by
    induction j with
    | zero => rw [start]; exact le_rfl
    | succ j ih => exact (grow v j).trans (Nat.succ_le_succ ih)
  have level (v : Lattice) (j : ℕ) (hj : j ≤ hex v) : hex (pointAt v j) = j := by
    induction hj using Nat.decreasingInduction with
    | self => rw [finish]
    | of_succ j _ ih =>
      exact le_antisymm (upper v j) (Nat.le_of_succ_le_succ (ih.symm.trans_le (grow v j)))
  have single (k : Fin 6) : move G.frame (eu k) = stride G.frame k := by
    have len : hex (eu k) = 1 := Rigid.hex_one.mpr ⟨k,rfl⟩
    have dir : pathDir (eu k) 0 = k := by
      apply Rec.Fibre.eu_inj
      simpa only [len,pointAt,sum_range_one] using finish (eu k)
    rw [move,len,steps,dir]
    rfl
  let T := ball N ×ˢ (univ : Finset (Fin 6))
  let X := G.components phys u
  let D (i : G.Sites) (a : Lattice × Fin 6) :=
    X (stride G.frame a.2 (move G.frame a.1 i)) - X (move G.frame a.1 i)
  have per (a : Lattice × Fin 6) : (∑ i, ‖D i a‖^2) = 2*G.gradient phys u :=
    (Equiv.sum_comp (move G.frame a.1) (fun i =>
      ‖X (stride G.frame a.2 i) - X i‖^2)).trans (G.stride_energy phys u a.2)
  have one (i : G.Sites) (hi : i ∈ I) :
      ‖G.diff phys u i (w i)‖^2 ≤ (N:ℝ) * ∑ a ∈ T, ‖D i a‖^2 := by
    let v := w i
    let A (j : ℕ) := (pointAt v j,pathDir v j)
    have len : hex v ≤ N := length i hi
    have room (j : ℕ) (hj : j ≤ hex v) : hex (pointAt v j) ≤ N :=
      (upper v j).trans (hj.trans len)
    have inj : Set.InjOn A ↑(range (hex v)) := by
      intro j hj k hk eq
      have same : pointAt v j = pointAt v k := congrArg Prod.fst eq
      exact (level v j (mem_range.mp hj).le).symm.trans
        ((congrArg hex same).trans (level v k (mem_range.mp hk).le))
    have sub : (range (hex v)).image A ⊆ T :=
      image_subset_iff.mpr fun j hj => mem_product.mpr
        ⟨Rec.Fibre.in_ball.mpr (room j (mem_range.mp hj).le),mem_univ _⟩
    let Y (j : ℕ) := X (move G.frame (pointAt v j) i)
    have each (j) (hj : j ∈ range (hex v)) : D i (A j) = Y (j+1) - Y j := by
      have lt := mem_range.mp hj
      have step := (flat i hi _ _ (room j lt.le) (room (j+1) lt)).1
      have delta : pointAt v (j+1) - pointAt v j = eu (pathDir v j) := by
        rw [increment,add_sub_cancel_left]
      rw [delta,single] at step
      exact congrArg (fun s => X s - Y j) step
    have along : (∑ j ∈ range (hex v), D i (A j)) = G.diff phys u i (w i) := by
      rw [sum_congr rfl each,sum_range_sub Y,diff_eq]
      simp only [Y,finish,start,move_zero,X,v]
    rw [← along]
    refine (Mod.sum_square (range (hex v)) (fun j => D i (A j))).trans ?_
    rw [card_range]
    exact mul_le_mul (Nat.cast_le.mpr len)
      (sum_le_sum_of_injOn A inj sub (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (N:ℝ) * ∑ a ∈ T, ∑ i, ‖D i a‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum fun _ _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      simp only [per,sum_const,nsmul_eq_mul,T,card_product,card_univ,Fintype.card_fin,
        Nat.cast_mul,Nat.cast_ofNat]
      ring

end Orient.Vib.Pinned.Net
