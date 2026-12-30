import Order.FringeBudget

/-! Each translated square has a weight equal to the reciprocal of
its area. Only the roots for which some translation cannot be enlarged
enter the cost. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q A B : ℝ} (G : Net b p y l q)

def tileRates (A : ℝ) {B : ℝ} (hb : 0 ≤ B) (n : ℕ) : GroupRates (Fin n) where
  side k := (16:ℝ)^k.val
  weight k := (G.fringe A k.val).card * (B/((16:ℝ)^k.val)^2)/6
  side_nn _ := by positivity
  weight_nn _ := by positivity

def price (B t : ℝ) (k : ℕ) := B/((16:ℝ)^k)^2 * rate (16^k) t

lemma price_nn (hb : 0 ≤ B) (t : ℝ) (k : ℕ) : 0 ≤ price B t k := by
  unfold price rate
  positivity

lemma rates_total (A : ℝ) (hb : 0 ≤ B) (n : ℕ) (t : ℝ) :
    6*(G.tileRates A hb n).total t = ∑ k ∈ range n, G.scaleBill A (price B t) k := by
  rw [GroupRates.total,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [tileRates,scaleBill,price,sum_const,nsmul_eq_mul]
  ring

lemma bill_per_site (hl : 0 < l) (pin : b.K.Nonempty) (ha : 1 ≤ A) (n : ℕ) :
    ∑ k ∈ range n, (G.fringe A k).card * (((16:ℝ)^k)^2)⁻¹ ≤
      fringeCost A * (6*b.depth p l y) := by
  let I := G.ext.active ×ˢ (univ : Finset (Fin 6))
  let f (s : G.Sites) := ((1+G.distance s)^2)⁻¹
  have mass : ∑ s ∈ I, f s ≤ 6*b.depth p l y := by
    rw [show I = _ from rfl,sum_product,Extension.active,sum_image G.ext.map.injective.injOn]
    simp only [f,distance,G.ext.positions,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
  have rel (k : ℕ) : G.fringe A k = I.filter (fun s => fringeAt A (G.distance s) k) := by
    ext s
    simp only [I,G.fringe_iff,mem_filter,mem_product,mem_univ,and_true]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass (fringeCost_pos ha).le)
  simp_rw [rel,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_filter]
  exact fringe_bound ha (G.depth_range hl pin s).1 n

lemma rates_budget (hl : 0 < l) (pin : b.K.Nonempty) (ha : 1 ≤ A)
    (hb : 0 ≤ B) (n : ℕ) :
    (G.tileRates A hb n).budget ≤ B * fringeCost A * b.depth p l y := by
  have cost := G.bill_per_site hl pin ha n
  have cap := mul_le_mul_of_nonneg_left cost (div_nonneg hb (by norm_num : (0:ℝ) ≤ 6))
  rw [mul_sum] at cap
  unfold GroupRates.budget
  refine le_trans (le_of_eq ?_) (cap.trans_eq (by ring))
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  simp only [tileRates,div_eq_mul_inv]
  ring

end Orient.Vib.Pinned.Net
