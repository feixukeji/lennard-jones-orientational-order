import Order.WideTile

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q A D E : ℝ} (G : Net b p y l q)
    {M : ℕ}

def activeSpokes := G.ext.active ×ˢ (univ : Finset (Fin 6))

theorem cost_cover (hl : 0 < l) (hp : p.L = M*l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (card : (b.placed p y).card = b.fixed+b.free) (ha : 150 ≤ A)
    (X Y : G.Sites → ℝ) (he : 0 ≤ E)
    (localEst : ∀ k, ∀ s ∈ G.fringe A k,
      |∑ w ∈ Block.square (16^k), X (move G.frame w s)| ≤
        D*(∑ w ∈ Block.square (16^k), Y (move G.frame w s)) + E) :
    |∑ s ∈ G.activeSpokes, X s| ≤ D*(∑ s ∈ G.activeSpokes, Y s) +
      E*(fringeCost A*(6*b.depth p l y)) := by
  let β (k : ℕ) := E * (((16:ℝ)^k)^2)⁻¹
  have nn (k) : 0 ≤ β k := by unfold β; positivity
  have bill : ∑ k ∈ range (2*M+1), G.scaleBill A β k ≤
      E*(fringeCost A*(6*b.depth p l y)) := by
    have cost := G.bill_per_site hl pin (by linarith only [ha] : 1 ≤ A) (2*M+1)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cost he)
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [scaleBill,sum_const,nsmul_eq_mul]
    exact mul_left_comm _ E _
  have side (Z : G.Sites → ℝ) (est : ∀ k, ∀ s ∈ G.fringe A k,
      (∑ w ∈ Block.square (16^k), Z (move G.frame w s)) ≤
        D*(∑ w ∈ Block.square (16^k), Y (move G.frame w s)) + E) :
      (∑ s ∈ G.activeSpokes, Z s) ≤ D*(∑ s ∈ G.activeSpokes, Y s) +
        E*(fringeCost A*(6*b.depth p l y)) := by
    have tile (k) (s) (hs : s ∈ G.fringe A k) :
        G.tileValue (fun i => Z i - D*Y i) k s ≤ β k := by
      rw [tileValue,sum_sub_distrib,← mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (est k s hs)) (by positivity)
    apply sub_le_iff_le_add'.mp
    rw [mul_sum,← sum_sub_distrib,activeSpokes,sum_product,Extension.active,
      sum_image G.ext.map.injective.injOn]
    exact (G.cover_sum hl hp hq tc fixed pin card ha _ β nn tile).trans bill
  refine abs_le'.mpr ⟨side X (fun k s hs => (abs_le'.mp (localEst k s hs)).1),?_⟩
  rw [← sum_neg_distrib]
  refine side (fun s => -X s) ?_
  intro k s hs
  rw [sum_neg_distrib]
  exact (abs_le'.mp (localEst k s hs)).2

end Orient.Vib.Pinned.Net
