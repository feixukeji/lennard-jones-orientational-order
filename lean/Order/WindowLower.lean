import Order.FrameWindow

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma inner_total (hl : 0 < l) (pin : b.K.Nonempty) (F : G.Sites → ℝ) (nn : ∀ i, 0 ≤ F i) :
    (∑ s, F s) ≤ 576 * ∑ s,
      (∑ v ∈ ball (G.innerRadius s), F (move G.frame v s))/(G.width s:ℝ)^2 := by
  let small (j : G.Sites) := Concrete.box (G.width j / 8)
  have one (j : G.Sites) : (1:ℝ) ≤ G.width j := by exact_mod_cast G.width_pos j
  have pos (j : G.Sites) := zero_lt_one.trans_le (one j)
  have count (j : G.Sites) : (G.width j:ℝ)^2 ≤ 64 * ((small j).card:ℝ) := by
    let k := G.width j / 8
    have side : (G.width j:ℝ) ≤ 8*(2*(k:ℝ)+1) := by
      exact_mod_cast (show G.width j ≤ 8*(2*k+1) by omega)
    change _ ≤ 64 * ((Concrete.box k).card:ℝ)
    rw [Concrete.box,card_product,Int.card_Icc,
      show (↑k+1-(-(k:ℤ))).toNat = 2*k+1 by omega,← pow_two]
    push_cast
    simpa only [mul_pow,show (8:ℝ)^2 = 64 by norm_num] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) side 2
  let back (j : G.Sites) (v : Lattice) := (move G.frame v).symm j
  have arrive (j v) : move G.frame v (back j v) = j := Equiv.apply_symm_apply _ _
  have fit (j : G.Sites) (v : Lattice) (hv : v ∈ small j) :
      v ∈ ball (G.innerRadius (back j v)) ∧ (G.width (back j v):ℝ) ≤ 3*G.width j := by
    have len : 4*hex v ≤ G.width j := by
      simp only [small,Concrete.box,mem_product,mem_Icc] at hv
      unfold hex rad
      omega
    have radius : 4*(hex v:ℝ) ≤ G.width j := by exact_mod_cast len
    have gap := G.width_gap hl pin (back j v) v
    rw [arrive] at gap
    obtain ⟨up,down⟩ := abs_sub_lt_iff.mp gap
    refine ⟨Rec.Fibre.in_ball.mpr ?_,by linarith only [down,radius,one j]⟩
    have room : 2*hex v < G.width (back j v)+1 := by
      exact_mod_cast (show 2*(hex v:ℝ) < (G.width (back j v):ℝ)+1 by
        linarith only [up,radius,Nat.cast_nonneg (α := ℝ) (hex v)])
    unfold innerRadius
    split <;> omega
  let pull (z : Σ _ : G.Sites, Lattice) : Σ _ : G.Sites, Lattice := ⟨back z.1 z.2,z.2⟩
  have recover : Function.LeftInverse (fun z : Σ _ : G.Sites, Lattice =>
      (⟨move G.frame z.2 z.1,z.2⟩ : Σ _ : G.Sites, Lattice)) pull := by
    rintro ⟨j,v⟩
    simp only [pull,arrive]
  calc
    _ ≤ 64 * ∑ j, ∑ _v ∈ small j, F j / (G.width j:ℝ)^2 := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc,
        le_div_iff₀ (pow_pos (pos j) 2),← mul_assoc,mul_comm (F j)]
      exact mul_le_mul_of_nonneg_right (count j) (nn j)
    _ ≤ _ := by
      rw [show (576:ℝ) = 64*9 by norm_num,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 64)
      simp only [sum_div,mul_sum]
      rw [sum_sigma',sum_sigma']
      refine sum_le_sum_of_injOn pull recover.injective.injOn (image_subset_iff.mpr ?_) ?_
        (fun _ _ _ => mul_nonneg (by norm_num) (div_nonneg (nn _) (sq_nonneg _)))
      · rintro ⟨j,v⟩ hv
        exact mem_sigma.mpr ⟨mem_univ _,(fit j v (mem_sigma.mp hv).2).1⟩
      rintro ⟨j,v⟩ hv
      have bound := (fit j v (mem_sigma.mp hv).2).2
      change F j / (G.width j:ℝ)^2 ≤
        9 * (F (move G.frame v (back j v)) / (G.width (back j v):ℝ)^2)
      rw [arrive,← mul_div_assoc,div_le_div_iff₀ (pow_pos (pos j) 2) (pow_pos (pos _) 2)]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) bound 2)
        (nn j)).trans_eq ?_
      ring

end Orient.Vib.Pinned.Net
