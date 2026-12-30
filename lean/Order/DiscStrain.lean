import Order.DiscFrame
import Orient.Rec.Fibre.FaceError

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib
open Concrete Rec.Fibre

theorem DiscFrame.defect {b : Record} {p : Period} {y : b.Space} {l u : ℝ} {i : Fin b.free}
    {c : AtRoot p b y l u i} {f : Fans b p y l} (g : DiscFrame c f) (hl : 0 < l)
    (small : ∀ i, (f i).tolerance ≤ 1/100) (v) (hv : ‖pt v‖ ≤ 3/5*u) :
    Defect c.atIndex l v (f (g.node v)).tolerance := by
  let F := f (g.node v)
  have ht : F.tolerance ≤ 1/50 := (small (g.node v)).trans (by norm_num)
  have nn := mul_nonneg F.nonneg hl.le
  refine ⟨F.nonneg, fun k => ?_⟩
  rw [← g.step v hv k, ← g.step v hv (k+1)]
  simp only [Fans.step, DiscFrame.directed, show k+1-g.angle v = k-g.angle v+1 by abel]
  let j := k - g.angle v
  constructor
  · exact (err_len hl (F.errors j).1).trans (by linarith only [nn])
  refine (hex_step hl F.nonneg ht (Fan.abs_err hl (F.errors j).1)
    (Fan.abs_err hl (F.errors (j+1)).1) ?_ (F.ccw j)).trans ?_
  · rw [sub_sub_sub_cancel_right]
    exact Fan.abs_err hl (F.errors j).2
  linarith only [nn]

end Orient.Vib
