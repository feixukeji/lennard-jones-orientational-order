import Order.GraphCore
import Order.RouteWindow

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q B : ℝ} (G : Net b p y l q)

def windowCost (B : ℝ) := 12*(2*B+1)*(4*B+3)^2

lemma window_bound (hb : 0 ≤ B) (phys : Bool) (u : b.Space) (k : ℕ)
    (I : Finset G.Sites) (flat : ∀ i ∈ I, FlatAt G.frame (reachSize B k) i)
    (w : G.Sites → Lattice) (length : ∀ i ∈ I, w i ∈ insert 0 (offsets (B*2^k))) :
    (∑ i ∈ I, ‖G.diff phys u i (w i)‖^2) ≤
      windowCost B * (8:ℝ)^k * G.gradient phys u := by
  let N := reachSize B k
  have scale : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have up : (N:ℝ) < 2*(B*2^k)+1 := Nat.ceil_lt_add_one (by positivity)
  have radius : (N:ℝ) ≤ (2*B+1)*2^k := by linarith only [up,scale]
  have count : ((ball N).card:ℝ) ≤ ((4*B+3)*2^k)^2 := by
    have cover : (ball N).card ≤ (Concrete.box N).card := card_filter_le _ _
    have square : (Concrete.box N).card = (2*N+1)^2 := by
      rw [Concrete.box,card_product,Int.card_Icc,
        show (↑N+1-(-(N:ℤ))).toNat = 2*N+1 by omega,pow_two]
    refine (Nat.cast_le.mpr (cover.trans_eq square)).trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [radius,scale]) _
  refine (G.window_energy phys u I N flat w (fun i hi => reach_mem hb (length i hi))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (G.gradient_nn phys u)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul radius count (Nat.cast_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_
  rw [windowCost,show (8:ℝ) = 2^3 by norm_num,pow_right_comm (2:ℝ) 3 k]
  ring

theorem list_sum {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E) (n : ℕ) (f : ℕ → ℝ)
    (cost : ∀ k < n, |f k| ≤ A*(3/32:ℝ)^k*(windowCost B * (8:ℝ)^k * E))
    (hb : 0 ≤ B) :
    |(∑ k ∈ range n, f k)/6| ≤ A*windowCost B*E := by
  have nn : 0 ≤ A*windowCost B*E := by unfold windowCost; positivity
  have total : ∑ k ∈ range n, (3/4:ℝ)^k ≤ 6 := by
    linarith only [geom_sum_mul (3/4:ℝ) n,show 0 ≤ (3/4:ℝ)^n by positivity]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6),div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left total nn))
  rw [mul_sum]
  refine sum_le_sum fun k hk => (cost k (mem_range.mp hk)).trans_eq ?_
  rw [show (3/4:ℝ) = 3/32*8 by norm_num,mul_pow]
  ring

end Orient.Vib.Pinned.Net
