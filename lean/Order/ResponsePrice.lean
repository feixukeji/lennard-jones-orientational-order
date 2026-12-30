import Order.ValueSlope
import Order.ChangeForce
import Order.ScoreChange

/-! A common constant for all regularizations and volume sizes. -/
noncomputable section
open LJ Filter Real
namespace Orient.Vib.Mod
open Concrete FinVol

def responseRate (G c : ℝ) := 2*(3*G+(3*G)^2/(c/4))
def shiftRate (G c : ℝ) := 4*((3*G)^2/(c/4))
def responsePrice (A V c b G : ℝ) :=
  A + (V+3*G^2*(1+6/c)) + (3*G)*(1+6/c) +
  ((responseRate G c + shiftRate G c)*(1+6/c)) +
  ((responseRate G c + 3*G^2 + G^2/(c/4))*(1+6/c)) + G*(1+6/b)

lemma price_parts {A V c b G : ℝ} (ha : 0 < A) (hv : 0 < V) (hc : 0 < c) (hb : 0 < b)
    (hg : 0 < G) :
    let B := responsePrice A V c b G
    A ≤ B ∧ V+3*G^2*(1+6/c) ≤ B ∧ (3*G)*(1+6/c) ≤ B ∧
    (responseRate G c + shiftRate G c)*(1+6/c) ≤ B ∧
    (responseRate G c + 3*G^2 + G^2/(c/4))*(1+6/c) ≤ B ∧ G*(1+6/b) ≤ B := by
  intro B
  have e : 0 < responseRate G c := by unfold responseRate; positivity
  have f : 0 < shiftRate G c := by unfold shiftRate; positivity
  have u : 0 < V+3*G^2*(1+6/c) := by positivity
  have v : 0 < 3*G*(1+6/c) := by positivity
  have z : 0 < (responseRate G c + shiftRate G c)*(1+6/c) := by positivity
  have t : 0 < (responseRate G c + 3*G^2 + G^2/(c/4))*(1+6/c) := by positivity
  have m : 0 < G*(1+6/b) := by positivity
  unfold B responsePrice
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma price_room (A V c b : ℝ) (w : Window) :
    ∀ᶠ a in table w, 15*responsePrice A V c b a.geometryBound ≤ a.Fbudget := by
  have pos := Gen.spacing_pos (hn w) w.hm
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
  let d := 2+Gen.spacing w.m w.n
  have dp : 0 < d := by unfold d; positivity
  have room := after (by decide : 23 < 26) (fun f =>
    (15*responsePrice A V c b (f 15)*d)^2) (by
      intro f j hj x
      rw [Function.update_of_ne (show 15 ≠ j by omega)])
  filter_upwards [room] with f h
  exact .of_forall fun _ _ _ => (le_div_iff₀ dp).mpr (le_sqrt_of_sq_le h.le)

end Orient.Vib.Mod
