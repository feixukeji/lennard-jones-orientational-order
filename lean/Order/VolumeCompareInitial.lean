import Order.VolumeCompareDefs
import Order.GasEnergyPacking

/-! The two charts of a comparison disc and the initial estimate from
the plane. Invariance in the plane is needed only for deletions. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Compare
open Concrete Thin

variable {r : Run} {j k : ℕ} {d : Disc} {x : Args k} {σ : Fin k → Bits} {o : Op k}
  {V : Correction}

def floorWeight (d : Disc) := 1/(1+d.R)^4

lemma floor_pos (d : Disc) : 0 < floorWeight d := by
  have := d.nonneg
  unfold floorWeight
  positivity

lemma lower {y : Plane} (hy : y ∈ Metric.closedBall d.z d.R) :
    floorWeight d ≤ weight d y := by
  have h : ‖y-d.z‖ ≤ d.R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  have one : 0 < 1+d.R-‖y-d.z‖ := by linarith
  unfold weight floorWeight
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ one.le (sub_le_self _ (norm_nonneg _)) _)

lemma right_ball (a : admissible r j d x σ o) (i : Fin k) :
    (d.e ∘ x) i ∈ Metric.closedBall (d.e d.z) d.S := by
  rw [Metric.mem_closedBall, Function.comp_apply, d.e.dist_eq]
  exact (Metric.mem_closedBall.mp (a.1 i)).trans d.nested

lemma right_sep (a : admissible r j d x σ o) (i l : Fin k) (ne : i ≠ l) :
    r.a.η < ‖(d.e ∘ x) i - (d.e ∘ x) l‖ := by
  rw [← dist_eq_norm, Function.comp_apply, Function.comp_apply, d.e.dist_eq, dist_eq_norm]
  exact a.2.1 i l ne

private lemma plane_eq (a : admissible r j d x σ o)
    (reg : Regular r.a.η (r.a.minL j) V) :
    mixed [o] (sector none V σ) (d.e ∘ x) Finset.univ =
      mixed [o] (sector none V σ) x Finset.univ := by
  rcases a.2.2.2 with del | he
  · have same (A : Finset (Fin k)) : sector none V σ (d.e ∘ x) A = sector none V σ x A := by
      let X : Cloud := A.image fun i => (x i, σ i)
      have sep : separated none r.a.η X := by
        intro u hu v hv ne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
        exact a.2.1 i l (fun h => ne (by rw [h]))
      have e := reg.2.1 X sep d.e
      rw [show X = A.image (fun i => (x i, σ i)) from rfl, Finset.image_image] at e
      exact e
    obtain ⟨i, b⟩ := o
    change b = none at del
    subst b
    simp only [mixed, same]
  rw [he]
  rfl

lemma initial (h : small r.a.η (r.a.minL j) (r.vol j) V)
    (hp : r.a.minL j ≤ d.p.L) (hq : r.a.minL j ≤ d.q.L) :
    control r j d V (r.vol j) := by
  intro k x σ o a
  have left := h.2.1 d.p hp d.z d.R d.left k x σ o a.1 a.2.1
  have right := h.2.1 d.q hq (d.e d.z) d.S d.right k (d.e ∘ x) σ o
    (right_ball a) (right_sep a)
  rw [plane_eq a h.1, Function.comp_apply, ← dist_eq_norm, d.e.dist_eq, dist_eq_norm] at right
  rw [difference, weight, mul_add, mul_one_div, mul_one_div]
  exact (abs_sub_le _ (mixed [o] (sector none V σ) x Finset.univ) _).trans
    (add_le_add left ((abs_sub_comm _ _).le.trans right))

end Orient.Evo.Volume.Compare
