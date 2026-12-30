import Order.ItemPrice
import Order.CoreEnergy
import Order.CoreGeometry
import Order.StaticStress
import Orient.Vib.Mod.Walls

/-! The factor from summing a worst entry of each list is cubic in its
radius. The shielded second derivative decays faster than this loss. -/
noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned.Net
open Concrete

theorem lists_bound (w : Window) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      ∀ l ∈ FinVol.interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
        (G : Net b p y l a.analytic), b.K = univ.image (fun j => p.wrap (b.pin j)) →
        (∀ i, Good l a.analytic (lifted b p y) (p.wrap (y i))) →
        ∀ phys n, ContDiff ℝ 2 (G.lists phys a U n) ∧ ∀ u v : b.Space,
          |Mod.D₂ (G.lists phys a U n) u v v| ≤ ε*G.gradient phys v := by
  have rad : ∀ᶠ a in table w, listRadius a = Mod.radius w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  have rr : 5 ≤ Mod.radius w := by
    have h : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
    have l := Exp.ell_pos (hn w) w.hm (zero_lt_one.trans h)
    unfold Mod.radius
    linarith [show 0 < 10 / Exp.ell w.m w.n (right w) by positivity]
  have bp := Mod.radius_pos w
  have pos : 0 < windowCost (Mod.radius w) := by unfold windowCost; positivity
  let A := ε / windowCost (Mod.radius w)
  have ha : 0 < A := div_pos he pos
  filter_upwards [rad,item_price w ha,half_margin w,analytic_range w,tight_range w]
    with a eq price mar hq tc
  intro U L reg norm l mem b p y G fixed good phys n
  have m := mar.2.2 l mem
  have hl : 0 < l := by linarith only [m.gap,m.eta]
  have hb : 5 ≤ listRadius a := eq.symm ▸ rr
  have nn : 0 ≤ listRadius a := by linarith
  let I := G.core (listRadius a)
  have geom (k) (i) (hi : i ∈ I k) := G.core_geometry hl hb tc fixed good hq.1 hi phys
  have cost (k) (i) (hi : i ∈ I k) :=
    price U L reg norm l m G phys k i (geom k i hi).2
  have sm (k) : ContDiff ℝ 2 (G.layer phys a U k) :=
    ContDiff.sum fun i hi => (cost k i hi).1
  have total : ContDiff ℝ 2 (G.lists phys a U n) :=
    (ContDiff.sum (s := range n) fun k _ => sm k).div_const _
  refine ⟨total,fun u v => ?_⟩
  let F k := Mod.D₂ (G.layer phys a U k) u v v
  have bound (k : ℕ) (_ : k < n) :
      |F k| ≤ A*(3/32:ℝ)^k*(windowCost (listRadius a) * (8:ℝ)^k * G.gradient phys v) := by
    choose! d hd fee using fun i hi => (cost k i hi).2 u v
    have charge := G.window_bound nn phys v k (I k) (fun i hi => (geom k i hi).1) d hd
    unfold F layer
    rw [Mod.hess_sum (I k) (G.item phys a U k) (fun i hi => (cost k i hi).1)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fee).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left charge (by positivity)
  have line := Mod.Line.sum (s := range n) (fun k _ =>
    Mod.Line.along ((sm k).contDiffAt (x := u)) v)
  have hess : Mod.D₂ (G.lists phys a U n) u v v = (∑ k ∈ range n, F k)/6 := by
    rw [← (Mod.Line.along (total.contDiffAt (x := u)) v).second.deriv]
    simpa only [lists,F,div_eq_inv_mul] using (line.scale (6:ℝ)⁻¹).second.deriv
  rw [hess]
  exact (list_sum ha.le (G.gradient_nn _ _) n F bound nn).trans_eq (by
    rw [eq,show A * windowCost (Mod.radius w) = ε from div_mul_cancel₀ _ pos.ne'])

end Orient.Vib.Pinned.Net
