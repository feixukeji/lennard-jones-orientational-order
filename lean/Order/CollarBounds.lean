import Order.CollarMass
import Order.CollarDual
import Order.CollarSlots
import Order.CollarGap

/-! Bounds for the unnormalized detail vectors on the enlargements.
The same estimates hold throughout the collar sequence. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {M a N d e : ℕ}

lemma collar_count (hm : 16 ≤ M) (h : 2*a ≤ patchSize M) :
    (enlarged (patchSize M) a).card ≤ M^2 := by
  rw [enlarged_card]
  exact Nat.pow_le_pow_left (by have := (scale_bounds hm).1; omega) _

lemma collar_edges (hm : 16 ≤ M) (h : 2*a ≤ patchSize M) :
    (Swap.Str.edges (enlarged (patchSize M) a)).card ≤ 6*M^2 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_univ,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left _ (collar_count hm h)

theorem detail_bound (hm : 16 ≤ M) (h : 2*a ≤ patchSize M)
    (f : Lattice → Fin N) (P : Law d (N*2)) (Q : Law e (N*2))
    {m : ℝ} (mass : 1 ≤ m*M) {B : ℝ} (hb : 262144 ≤ B)
    (z : Sample d e) (j : ℕ) (hj : j < rootLevel M+1) :
    let S := region (enlarged (patchSize M) a) f
    let Y := B*M^2*S.total P Q M m z
    Cpl.energy P Q (sliceDir M a f j) z ≤ (1/4:ℝ)^j*Y ∧
      Cpl.energy P Q (sliceDir M a f j) z ≤ Y/(Cpl.factor M m)^4 := by
  intro S Y
  let D := enlarged (patchSize M) a
  let n := patchSize M
  let T := square n
  let R := S.total P Q M m z
  let L := gap P Q z
  let k := FinVol.cost (2^j) (Cpl.factor M m)
  have nn : 0 ≤ k := by unfold k FinVol.cost; positivity
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have nr : 0 ≤ R := Box.total_nn p _
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (size_pos M)
  have one (b) (mem : b ∈ corners a) :
      Swap.Str.mass₂ T (part M (field (shifted f b) L) j) ≤
        65536 * k * R * (M:ℝ)^2 := by
    have le := square_cost hm mass (Nat.le_of_lt_succ hj) (field (shifted f b) L)
    have lower := shift_bound (n := n) f L mem
    have e : Swap.Str.gradient T (field (shifted f b) L) +
        weight M m*Swap.Str.mass₂ T (field (shifted f b) L) ≤ R := by
      unfold R S
      rw [box_totals _ _ _ _ _ mass]
      exact add_le_add lower.2 (mul_le_mul_of_nonneg_left lower.1 (weight_pos p m).le)
    have nM : (n:ℝ) ≤ M := by
      exact_mod_cast (show n ≤ M by unfold n; have := (scale_bounds hm).1; omega)
    exact ((div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp
      (le.trans (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 65536*k)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le nM _) (by positivity))
  have lim : Cpl.energy P Q (sliceDir M a f j) z ≤ k*Y := by
    simp only [Cpl.energy,← gap_eval]
    refine (slice_sum h f L j).trans ((sum_le_sum one).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have size : ((corners a).card:ℝ) * 65536 ≤ B :=
      le_trans (by linarith [show ((corners a).card:ℝ) ≤ 4 by exact_mod_cast corner_count a]) hb
    exact (le_of_eq (by ring : ((corners a).card:ℝ)*(65536*k*R*(M:ℝ)^2) =
      ((corners a).card:ℝ)*65536*(k*R*(M:ℝ)^2))).trans
      ((mul_le_mul_of_nonneg_right size (by positivity)).trans_eq
        (by change B*(k*R*(M:ℝ)^2) = k*(B*M^2*R); ring))
  have py : 0 ≤ Y := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) nr
  constructor
  · refine lim.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) py)
    rw [pow_right_comm,← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact lim.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) py).trans_eq
    (by rw [one_div,div_eq_inv_mul]))

end Orient.Vib.Block
