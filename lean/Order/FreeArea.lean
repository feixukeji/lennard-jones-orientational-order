import Order.AxisMean

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma free_area (hl : 0 < l) (hq : a.analytic ≤ 1/100) (buf : 2 ≤ a.buffer)
    (ok : Buffered a p b y l) (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (θ : G.Angles) :
    |(∑ i ∈ G.ext.active, (G.fans i).radialSum (θ i)) -
        3*(covered p l a.analytic (b.placed p y) b.K - b.free)| ≤ spokeError G.fans θ := by
  have room : 13/10*l ≤ a.buffer*l := by
    have bound : (2:ℝ) ≤ a.buffer := by exact_mod_cast buf
    exact mul_le_mul_of_nonneg_right (by linarith only [bound]) hl.le
  have each (i : Fin b.free) :
      |(G.fans (G.ext.map i)).radialSum (θ (G.ext.map i)) -
        3*(share l a.analytic (p.lift (points (b.placed p y))).val (p.wrap (y i))-1)| ≤
        (G.fans (G.ext.map i)).frameError (θ (G.ext.map i)) := by
    have good := free_buffer hl room ok i
    rw [← G.ext.same,← G.ext.positions i] at good ⊢
    let f := G.fans (G.ext.map i)
    exact f.share_error hl ((G.tol _).trans hq) good.1
      (fun k => good.2 _ (f.mem k) (f.spoke k)) (θ (G.ext.map i))
  have area := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => each i)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at area
  have cost : (∑ i ∈ G.ext.active, (G.fans i).frameError (θ i)) ≤ spokeError G.fans θ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [Extension.active,sum_image G.ext.map.injective.injOn] at cost ⊢
  rw [free_covered card fixed]
  exact area.trans cost

end Orient.Vib.Pinned.Net
