import Order.WedgeCharge
import Order.ShortTravel

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

theorem sum_localCost (hl : 0 < l) (hq : a.analytic ≤ 1/100)
    (card : (b.placed p y).card = b.fixed+b.free)
    (phys : Bool) (u : b.Space) {r : ℝ} (hr : 0 ≤ r) :
    ∑ i, localSum p y (G.localCost phys u) (y i) r ≤
      (16*r/l+5)^2 * (41^2*800*G.gradient phys u) := by
  have apart := G.free_apart hl hq card
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.local_total phys u) (sq_nonneg _))
  unfold localSum
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have nn : 0 ≤ G.localCost phys u i := sum_nonneg fun _ _ => sq_nonneg _
  apply mul_le_mul_of_nonneg_right _ nn
  rw [show 16*r/l = 4*r/(l/4) by ring]
  exact Rec.period_count (z := y i) (by positivity : 0 < l/4) hr
    (apart.mono (filter_subset _ _)) (fun _ hj => (mem_filter.mp hj).2)

end Orient.Vib.Pinned.Net
