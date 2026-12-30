import Order.DepthScale

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete

def weight (n : ℕ) (v : Lattice) : ℝ := max 0 ((n:ℝ)-hex v)

lemma weight_bound (n : ℕ) (v : Lattice) : 0 ≤ weight n v ∧ weight n v ≤ n := by
  exact ⟨le_max_left _ _,max_le (Nat.cast_nonneg _) (sub_le_self _ (Nat.cast_nonneg _))⟩

lemma weight_gap (n m : ℕ) (v w : Lattice) :
    |weight n v - weight m w| ≤ |(n:ℝ)-m| + hex (v-w) := by
  have tri (a b : Lattice) : (hex a:ℝ) ≤ (hex (a-b):ℝ) + hex b := by
    have h := Rec.Fibre.hex_add (a-b) b
    rw [sub_add_cancel] at h
    exact_mod_cast h
  have back := tri w v
  rw [← neg_sub v w,hex_neg] at back
  have gap : |(hex v:ℝ) - hex w| ≤ hex (v-w) := by
    rw [abs_le]
    constructor <;> linarith only [tri v w,back]
  unfold weight
  rw [max_comm 0,max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add le_rfl gap)

lemma ball_card (n : ℕ) : ((ball n).card:ℝ) ≤ (2*(n:ℝ)+1)^2 := by
  have cover : (ball n).card ≤ (Concrete.box n).card := card_filter_le _ _
  rw [Concrete.box,card_product,Int.card_Icc,
    show (↑n+1-(-(n:ℤ))).toNat = 2*n+1 by omega,← pow_two] at cover
  exact_mod_cast cover

lemma weight_mass (n : ℕ) : (n:ℝ)^3 / 32 ≤ ∑ v ∈ ball n, weight n v := by
  let k := n/4
  have inner (v : Lattice) (hv : v ∈ Concrete.box k) : 2*hex v ≤ n := by
    simp only [Concrete.box,mem_product,mem_Icc] at hv
    unfold hex rad
    omega
  have sub : Concrete.box k ⊆ ball n := by
    intro v hv
    exact Rec.Fibre.in_ball.mpr (by have := inner v hv; omega)
  have side : (n:ℝ)/4 ≤ 2*(k:ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (2*k+1)*4 by omega)
  have count : ((n:ℝ)/4)^2 ≤ (Concrete.box k).card := by
    rw [Concrete.box,card_product,Int.card_Icc,
      show (↑k+1-(-(k:ℤ))).toNat = 2*k+1 by omega,← pow_two]
    push_cast
    exact pow_le_pow_left₀ (by positivity) side 2
  calc
    _ = ((n:ℝ)/4)^2 * ((n:ℝ)/2) := by ring
    _ ≤ ((Concrete.box k).card:ℝ) * ((n:ℝ)/2) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ = ∑ _v ∈ Concrete.box k, (n:ℝ)/2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ Concrete.box k, weight n v := by
      refine sum_le_sum fun v hv => le_trans ?_ (le_max_right _ _)
      have h : 2*(hex v:ℝ) ≤ n := by exact_mod_cast inner v hv
      linarith only [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun v _ _ => (weight_bound n v).1

end Orient.Vib.Pinned
