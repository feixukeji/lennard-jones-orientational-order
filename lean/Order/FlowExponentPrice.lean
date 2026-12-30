import Order.FlowExponentDifference

/-! The singleton price keeps a local indicator and the original
quadratic packing cost, before enlarging powers of the radius. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Flow.Exponent
open Concrete Thin

variable {r : Run} {j : ℕ} {p : Period} {z : Plane} {L : List Plane}

private lemma near_factor (a : Params) : 8 * FlowTree.count ≤ factor a := by
  have one := FlowTree.count_one
  have ks := Swap.K_large a
  have pow : 1 ≤ (1+100*K₀ a)^6 := one_le_pow₀ (by linarith)
  exact ((le_mul_of_one_le_right (by positivity : 0 ≤ 8 * FlowTree.count) pow).trans
    (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le one one))).trans
    (near_loss a)

private lemma far_factor (a : Params) : 16 * packing a * FlowTree.loss ≤ factor a := by
  have one := FlowTree.count_one
  have := FlowTree.loss_pos
  have := packing_nn a
  exact (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le one one)).trans
    (far_loss a)

lemma near_prices (s : Scale r j p) (hz : z ∈ p.domain) (hi : L.length ≤ 7)
    {x : Plane} (m : x ∈ L) (near : sepDist p x z ≤ nearRadius r.a j)
    {u : ℝ} (b : u ≤ 8*r.B₀ j * flowTree p L) :
    u ≤ group r j p z L ∧ u ≤ price r j p z L := by
  have g := b.trans (near_group s.base s.radius hi m near)
  refine ⟨g,?_⟩
  match L with
  | [] => exact g
  | [a] =>
    have eq := List.mem_singleton.mp m
    subst a
    have bn := s.base
    have fn := factor_one r.a
    have wn := FlowTree.pos p [z,x]
    rw [price,first,ite_eq_left (s.close hz near)]
    calc
      u ≤ 8*r.B₀ j * FlowTree.count :=
        b.trans (mul_le_mul_of_nonneg_left (FlowTree.upper p (by simp)) (by positivity))
      _ = 8*FlowTree.count * r.B₀ j := by ring
      _ ≤ factor r.a * r.B₀ j := mul_le_mul_of_nonneg_right (near_factor _) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  | _::_::_ => exact g

lemma far_prices (s : Scale r j p) (lo : 1 ≤ L.length) {u : ℝ}
    (b : u ≤ farRate r j p z L + farRate r j p z L) :
    u ≤ group r j p z L ∧ u ≤ price r j p z L := by
  have h : u ≤ 16 * packing r.a * FlowTree.loss * r.B₀ j * (r.a.R j:ℝ)^2 *
      flowTree p (z::L) := b.trans_eq (by unfold farRate; ring)
  have g := h.trans (far_group s.base s.radius z p lo)
  refine ⟨g,?_⟩
  match L with
  | [] => exact g
  | [a] =>
    have bn := s.base
    have fn := factor_one r.a
    have wn := FlowTree.pos p [z,a]
    rw [price,first]
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by split <;> simp)) (by positivity)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (far_factor _) (by positivity)) (by positivity)) wn.le
  | _::_::_ => exact g

end Orient.Evo.Flow.Exponent
