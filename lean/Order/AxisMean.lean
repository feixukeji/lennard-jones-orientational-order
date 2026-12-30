import Order.LinearPressure

/-! A common rotation of all output frames can remove the transverse
component of the mean spoke. Relative turns are unchanged. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def adjustAngle (a : G.Angles) (t : ℝ) : G.Angles := fun i => a i + t

def meanAxis (a : G.Angles) := ∑ s, G.localAxes a s (l⁻¹ • G.fans.step s)

def balanced (a : G.Angles) := (∑ s, G.fans.gamma a s) = 0

lemma normalized_step (a : G.Angles) (s : G.Sites) (k : Fin 6) :
    let e := adjust G.ext.layout k s
    G.localAxes a s (l⁻¹ • G.fans.step e) =
      (1+G.fans.alpha a e) • pt (eu k) + G.fans.gamma a e • rotJ (pt (eu k)) := by
  intro e
  rw [G.fans.direction_edge a e,map_add,map_smul,map_smul,G.local_normal]
  simp only [e,G.local_direction]

lemma mean_step (a : G.Angles) (k : Fin 6) :
    (∑ s, G.localAxes a s (l⁻¹ • G.fans.step (adjust G.ext.layout k s))) =
      ((Fintype.card G.Sites:ℝ)+radialTotal G.fans a) • pt (eu k) +
        (∑ s, G.fans.gamma a s) • rotJ (pt (eu k)) := by
  simp only [G.normalized_step,sum_add_distrib,← sum_smul,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  rw [Equiv.sum_comp (adjust G.ext.layout k) (G.fans.alpha a),
    Equiv.sum_comp (adjust G.ext.layout k) (G.fans.gamma a),G.fans.radial_sum]

lemma meanAxis_eq (a : G.Angles) :
    G.meanAxis a = ((Fintype.card G.Sites:ℝ)+radialTotal G.fans a) • pt (eu 0) +
      (∑ s, G.fans.gamma a s) • rotJ (pt (eu 0)) := by
  have h (s : G.Sites) : adjust G.ext.layout 0 s = s := Prod.ext rfl (add_zero _)
  simpa only [h,meanAxis] using G.mean_step a 0

end Orient.Vib.Pinned.Net
