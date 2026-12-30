import Order.ShortForce
import Order.ShortIndex

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Mod
open Concrete FinVol

def shortForm {M : ℕ} (a : Params) (U : Correction) (x r : ℝ) (X Y : Field M) :=
  avgH (pairs a x r) X Y + avgH (partialLists a U x (shortLevels a M r)) X Y

lemma short_drive {M : ℕ} {a : Params} {U : Correction} {x L : ℝ} (m : Margin a x)
    (reg : Regular a.η L U) (r : ℝ) (X Y T : Field M) :
    shortForm a U x r X Y (X-Y) T =
      fderiv ℝ (nearEnergy a U x r (shortLevels a M r)) X T -
      fderiv ℝ (nearEnergy a U x r (shortLevels a M r)) Y T := by
  have hp := pairs_smooth (M := M) m r
  have hl := partialLists_smooth (M := M) (S := shortLevels a M r) m reg
  have add (Z : Field M) := fderiv_fun_add (hp.differentiable (by norm_num) Z)
    (hl.differentiable (by norm_num) Z)
  rw [shortForm, add_apply, add_apply, avgH_drive hp, avgH_drive hl]
  unfold nearEnergy
  rw [add X, add Y, add_apply, add_apply]
  abel

theorem short_form_lower (w : Window) :
    ∃ c > 0, ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      ∀ x ∈ interval a.w, ∀ r, 1 ≤ r → ∀ M, 0 < M → ∀ X Y Z : Field M,
      c*edges Z ≤ shortForm a U x r X Y Z Z := by
  obtain ⟨c,C,hc,_,forms⟩ := periodic_pairs w
  have rad := radius_pos w
  have cost : 0 < pathCost (radius w) := by unfold pathCost; positivity
  let δ := c/(10*pathCost (radius w))
  have hd : 0 < δ := by unfold δ; positivity
  have radiusEq : ∀ᶠ a in table w, listRadius a = radius w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [forms, list_budget w hd, domains w, radiusEq] with a pair lists dom eq
  intro U L reg norm x hx r hr M hm X Y Z
  have m := dom.margin x hx
  have lower := (avgH_bounds (a := c*edges Z) (b := C*edges Z) (pairs_smooth m r) X Y Z
    (fun t _ => pair x hx M hm r hr (line X Y t) Z)).1
  have sub : shortLevels a M r ⊆ levels a M := filter_subset _ _
  have correction := partial_low m reg (by rw [eq]; exact rad.le) hd.le
    (lists U L reg norm x hx M) sub X Y Z
  rw [eq, show δ * pathCost (radius w) = c/10 by unfold δ; field_simp] at correction
  rw [shortForm, add_apply, add_apply]
  linarith only [lower, correction]

end Orient.Vib.Mod
