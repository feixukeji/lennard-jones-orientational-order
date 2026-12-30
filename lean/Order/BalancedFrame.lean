import Order.AxisBalance
import Order.FrameInvariant

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

theorem balanced_frame {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    (G : Net b p y l q) (a : G.Angles) :
    ∃ θ : G.Angles, G.balanced θ ∧ spokeError G.fans θ ≤ spokeError G.fans a ∧
      G.fans.rotation θ = G.fans.rotation a := by
  obtain ⟨t,eq⟩ := Rigid.turn_to (G.meanAxis a) (‖G.meanAxis a‖ • pt (eu 0))
  have unit : ‖pt (eu 0)‖ = 1 := Rigid.unit_norm _
  rw [norm_smul,unit,mul_one,norm_norm,sub_self,abs_zero,dist_eq_zero] at eq
  obtain ⟨zero,price⟩ := G.axis_optimal a (G.adjustAngle a t) ((G.adjust_mean a t).trans eq)
  exact ⟨_,zero,price,funext fun s => G.adjust_rotation a s t⟩

end Orient.Vib.Pinned.Net
