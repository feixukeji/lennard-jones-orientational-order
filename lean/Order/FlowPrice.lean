import Order.FlowChannel
import Order.FlowLocal

/-! Products of derivatives based at one integration centre. Scaling by
the square of the tree count absorbs the loss when two trees are joined. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Thin

def packing (a : Params) := (12*K₀ a/(a.η/2)+1)^2

def factor (a : Params) :=
  100 * FlowTree.count^3 * (1+FlowTree.loss) * (1+packing a) * (1+100*K₀ a)^6

def group (r : Run) (j : ℕ) (p : Period) (z : Plane) (L : List Plane) :=
  (factor r.a * r.B₀ j * (r.a.R j:ℝ)^8)^L.length * flowTree p (z::L) /
    (FlowTree.count * FlowTree.count)

def first (r : Run) (j : ℕ) (p : Period) (z x : Plane) :=
  factor r.a * r.B₀ j *
    ((if Swap.Close p (p.wrap x) (2*nearRadius r.a j) z then 1 else 0) +
      (r.a.R j:ℝ)^2 * flowTree p [z,x])

def price (r : Run) (j : ℕ) (p : Period) (z : Plane) (L : List Plane) :=
  match L with
  | [x] => first r j p z x
  | _ => group r j p z L

variable {r : Run} {j : ℕ} {p : Period} {z x : Plane} {L A B : List Plane}

lemma packing_nn (a : Params) : 0 ≤ packing a := sq_nonneg _

lemma factor_base (a : Params) :
    100 * FlowTree.count^3 * (1+FlowTree.loss) * (1+packing a) ≤ factor a := by
  have := FlowTree.count_one
  have := FlowTree.loss_one
  have := packing_nn a
  have := Swap.K_large a
  exact le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

lemma factor_one (a : Params) : 1 ≤ factor a := by
  refine le_trans ?_ (factor_base a)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ FlowTree.count_one))
      (le_add_of_nonneg_right FlowTree.loss_pos.le))
    (le_add_of_nonneg_right (packing_nn a))

lemma price_nn (r : Run) (j : ℕ) (p : Period) (z : Plane) (L : List Plane)
    (bn : 1 ≤ r.B₀ j) : 0 ≤ price r j p z L := by
  have fn := factor_one r.a
  have pn := FlowTree.pos p
  have cnt := FlowTree.count_one
  have g (L : List Plane) : 0 ≤ group r j p z L := by
    have := pn (z::L)
    unfold group
    positivity
  unfold price
  split
  · rename_i x
    have := pn [z,x]
    unfold first
    split <;> positivity
  exact g _

lemma group_nn (r : Run) (j : ℕ) (p : Period) (z : Plane) (L : List Plane)
    (bn : 1 ≤ r.B₀ j) : 0 ≤ group r j p z L := by
  have := factor_one r.a
  have := FlowTree.count_one
  have := FlowTree.pos p (z::L)
  unfold group
  positivity

lemma group_glue (bn : 1 ≤ r.B₀ j) (p : Period) (z : Plane) (len : L.length ≤ 7)
    (h : L.Perm (A ++ B)) :
    group r j p z A * group r j p z B ≤ group r j p z L := by
  have := factor_one r.a
  have cp := zero_lt_one.trans_le FlowTree.count_one
  have e : L.length = A.length + B.length := h.length_eq.trans (List.length_append ..)
  let d := FlowTree.count * FlowTree.count
  let c := factor r.a * r.B₀ j * (r.a.R j:ℝ)^8
  have n : 0 ≤ c := by unfold c; positivity
  have dp : 0 < d := by unfold d; positivity
  calc
    _ = c^L.length / d^2 * (flowTree p (z::A)*flowTree p (z::B)) := by
      unfold group c d
      rw [e,pow_add]
      ring
    _ ≤ c^L.length / d^2 * (d*flowTree p (z::L)) :=
      mul_le_mul_of_nonneg_left (FlowTree.glue p z len h) (by positivity)
    _ = c^L.length * flowTree p (z::L) / d := by field_simp

lemma far_loss (a : Params) :
    16 * packing a * FlowTree.loss * (FlowTree.count*FlowTree.count) ≤ factor a := by
  have ha := FlowTree.loss_one
  have hc := FlowTree.count_one
  have hp := packing_nn a
  refine le_trans ?_ (factor_base a)
  rw [show 16*packing a*FlowTree.loss*(FlowTree.count*FlowTree.count) =
    16 * FlowTree.count^2 * FlowTree.loss * packing a by ring]
  gcongr <;> linarith

lemma near_loss (a : Params) :
    8 * FlowTree.count * (1+100*K₀ a)^6 * (FlowTree.count*FlowTree.count) ≤ factor a := by
  have hn := FlowTree.count_one
  have ha := FlowTree.loss_one
  have hp := packing_nn a
  rw [show 8 * FlowTree.count * (1+100*K₀ a)^6 * (FlowTree.count*FlowTree.count) =
    8 * FlowTree.count^3 * (1+100*K₀ a)^6 by ring]
  refine mul_le_mul_of_nonneg_right ?_ (Even.pow_nonneg (by decide : Even 6) _)
  exact ((mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 100)
    (by positivity : 0 ≤ FlowTree.count^3)).trans
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+FlowTree.loss))).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))

lemma single_growth (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ))
    (z : Plane) (p : Period) (l : 1 ≤ L.length) :
    factor r.a * r.B₀ j * (r.a.R j:ℝ)^8 * flowTree p (z::L) /
      (FlowTree.count*FlowTree.count) ≤ group r j p z L := by
  have f := factor_one r.a
  have count := FlowTree.count_one
  have pos := FlowTree.pos p (z::L)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ pos.le) (by positivity)
  exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le f bn) (one_le_pow₀ rn)) (by omega)

lemma far_group (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ))
    (z : Plane) (p : Period) (l : 1 ≤ L.length) :
    16 * packing r.a * FlowTree.loss * r.B₀ j * (r.a.R j:ℝ)^2 * flowTree p (z::L) ≤
      group r j p z L := by
  have f := factor_one r.a
  have count := FlowTree.count_one
  have pos := FlowTree.pos p (z::L)
  have := packing_nn r.a
  have := FlowTree.loss_pos
  refine le_trans ?_ (single_growth bn rn z p l)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 16 * packing r.a * FlowTree.loss * (FlowTree.count*FlowTree.count) *
        r.B₀ j * (r.a.R j:ℝ)^2 * flowTree p (z::L) := by ring
    _ ≤ _ := by gcongr; exact far_loss _; norm_num

lemma near_group (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ))
    (len : L.length ≤ 7) (m : x ∈ L) (near : sepDist p x z ≤ nearRadius r.a j) :
    8 * r.B₀ j * flowTree p L ≤ group r j p z L := by
  let R := (r.a.R j:ℝ)
  let K := K₀ r.a
  have cp := FlowTree.count_one
  have k : 1 ≤ K := Swap.K_large r.a
  have h := FlowTree.pos p L
  have f := FlowTree.pos p (z::L)
  have d := Thin.d_nonneg p x z
  have e : 1+Thin.d p x z ≤ (1+100*K)*R := by
    change Thin.d p x z ≤ 100*K*R at near
    change 1 ≤ R at rn
    linarith
  have root : flowTree p L ≤ FlowTree.count * flowTree p (z::L) * ((1+100*K)*R)^6 := by
    have b := FlowTree.attach p z len m
    rw [Thin.K6,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
    exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 6) (by positivity))
  refine (mul_le_mul_of_nonneg_left root (show 0 ≤ 8*r.B₀ j by positivity)).trans
    (le_trans ?_ (single_growth bn rn z p (List.length_pos_of_mem m)))
  rw [le_div_iff₀ (by positivity),mul_pow]
  calc
    _ = 8 * FlowTree.count * (1+100*K)^6 * (FlowTree.count*FlowTree.count) * r.B₀ j *
        R^6 * flowTree p (z::L) := by ring
    _ ≤ _ := by
      unfold R K
      have := factor_one r.a
      gcongr
      exact near_loss _
      norm_num

end Orient.Evo.Flow
