import Order.IndexWalls
import Order.WallIndex

/-! The reference spacing used to install a wall was fixed when its
level first appeared. The mean fan is still a frame at that spacing. -/
noncomputable section
open LJ LJ.Local Real Filter
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete Rec.Fibre

lemma analytic_precision (w : Window) : ∀ᶠ a in table w, a.analytic ≤ 1/2000 := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 2 < 26) 2000] with h hh
  exact .of_forall fun _ _ _ => (inv_anti₀ (by norm_num) hh.le).trans_eq (one_div _).symm

variable {l q u β τ : ℝ} {p : Period} {b : Record} {y : b.Space} {x : Plane}

lemma frozen_spokes {S : Set Plane} (a : Fan l S x)
    (fr : Frozen l u β τ) (small : a.tolerance ≤ 1/2000)
    (k : Fin 6) (v : Plane) (f : Fin 6 → Plane)
    (eq : ∀ h, f h - v = a.v (k+h) - x) :
    Spokes u v f 0.003 := by
  have drift : Frozen l u (1/2000) (1/1000) :=
    ⟨fr.pos,by norm_num,le_rfl,by norm_num,by norm_num,
      fr.drift.trans (div_le_div_of_nonneg_right fr.small (by norm_num))⟩
  refine spokes_of_err fr.positive drift.tau.le (by norm_num) fun j => ?_
  have between : f (j+1) - f j = a.v (k+j+1) - a.v (k+j) := by
    rw [← sub_sub_sub_cancel_right (f (j+1)) (f j) v,eq,eq,← add_assoc,sub_sub_sub_cancel_right]
  rw [between,eq,eq,← add_assoc]
  exact ⟨drift.change ((a.errors _).1.trans small),drift.change ((a.errors _).2.trans small),
    a.ccw _⟩

lemma frozen_full {i : Fin b.free} (a : Fan l (lifted b p y) (p.wrap (y i)))
    (fr : Frozen l u β τ) (k : Fin 6) (v : Plane) (f : Fin 6 → Plane)
    (eq : ∀ h, f h - v = a.v (k+h) - p.wrap (y i))
    (root : p.wrap v = p.wrap (y i))
    (z : Plane) (hz : z ∈ lifted b p y) (ne : z ≠ v) (close : ‖z-v‖ ≤ 1.2*u) :
    ∃ h, f h = z := by
  obtain ⟨w,hw⟩ := (p.wrap_spec v).2
  rw [root] at hw
  have shifted : z-p.shift w ∈ lifted b p y := shifted_support hz w
  have step : z-p.shift w-p.wrap (y i) = z-v := by rw [hw]; abel
  have near' : near l (p.wrap (y i)) (z-p.shift w) := by
    refine ⟨sub_ne_zero.mp ?_,?_⟩
    · rw [step]
      exact sub_ne_zero.mpr ne
    rw [step]
    linarith only [close,fr.bounds.2,fr.pos]
  obtain ⟨j,hj⟩ := a.covers _ shifted near'
  refine ⟨j-k,sub_left_injective (b := v) ?_⟩
  change f (j-k) - v = z - v
  rw [eq,add_sub_cancel,hj,step]

end Orient.Vib.Pinned
