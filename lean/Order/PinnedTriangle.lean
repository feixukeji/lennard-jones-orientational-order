import Order.ChartPairs

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {ι : Type} [Fintype ι] {N : ℕ} {Z X : ι → Patch}

def triangleLong (X : ι → Patch) (v : Lattice) :=
  ∑ i, (proj v (edge X v i) + proj (R v) (edge X (R v) i) +
    proj (R (R v)) (edge X (R v) i - edge X v i))

def polar (X : ι → Patch) (v : Lattice) :=
  (triangleLong X v + triangleLong X (-v))/2

theorem Consistent.triangle (h : Consistent N Z X) (v : Lattice) (hv : hex v ≤ N) :
    ∑ i, (‖edge X v i‖^2 + ‖edge X (R v) i‖^2 +
      ‖edge X (R v) i-edge X v i‖^2) = orbit (grad X) v := by
  have shift := h v (R v) hv (by rwa [hex_R]) _ norm_covariant
  rw [← R_two] at shift
  simp only [sumPair] at shift
  simp only [sum_add_distrib, orbit, grad, edge, sub_sub_sub_cancel_right, shift]

theorem Consistent.polar_bounds (h : Consistent N Z X) (v : Lattice) (hv : hex v ≤ N)
    (hr : 0 < ‖pt v‖) :
    orbit (grad X) v ≤ 4*polar X v ∧ 4*polar X v ≤ 3*orbit (grad X) v := by
  have one (w : Lattice) (hw : hex w ≤ N) (hp : 0 < ‖pt w‖) :
      let c := 2*√3*(area X w + area X (R (R w)) - area X (R w))
      orbit (grad X) w ≤ 4*triangleLong X w + c ∧
        4*triangleLong X w ≤ 3*orbit (grad X) w + c := by
    have shift : (∑ i, Local.cross (X i w) (X i (R w))) = area X (R (R w)) := by
      rw [R_two]
      exact h w (R w) hw (by rwa [hex_R]) _ wedge_covariant
    have wedge : (∑ i, Local.cross (edge X w i) (edge X (R w) i)) =
        area X w + area X (R (R w)) - area X (R w) := by
      rw [← shift, area, area, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [edge, Local.cross, PiLp.sub_apply]
      ring
    dsimp only
    rw [← wedge, ← h.triangle w hw, triangleLong]
    simp only [mul_sum, ← sum_add_distrib]
    exact ⟨sum_le_sum fun i _ => (Vib.face w hp (edge X w i) (edge X (R w) i)).1,
      sum_le_sum fun i _ => (Vib.face w hp (edge X w i) (edge X (R w) i)).2⟩
  have a := one v hv hr
  have b := one (-v) (by rwa [hex_neg]) (by rwa [pt_neg, norm_neg])
  have h₁ : hex (R v) ≤ N := by rwa [hex_R]
  have h₂ : hex (R (R v)) ≤ N := by rwa [hex_R]
  simp only [orbit, polar, R_neg, h.grad_neg hv, h.grad_neg h₁, h.grad_neg h₂,
    h.area_neg hv, h.area_neg h₁, h.area_neg h₂] at a b ⊢
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

end Orient.Vib.Pinned
