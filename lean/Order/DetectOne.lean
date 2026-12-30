import Order.TriggerOne
import Order.ExitTuning
import Orient.Rec.Fibre.Entries

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

lemma disc_lift {p : Period} {z x : Plane} {d : ℝ} (hx : x ∈ p.domain)
    (room : 4*d < p.L) (h : sepDist p x z < d) : ‖liftAt p z x-z‖ < d := by
  obtain ⟨v,hv⟩ := p.sep_approx h
  rw [show x-z+p.shift v = x+p.shift v-z by abel] at hv
  have g := (gauge_bound p (x+p.shift v-z)).trans_lt
    (show 4/3*‖x+p.shift v-z‖ < p.L/2 by linarith [p.pos])
  rwa [← p.wrap_shift hx v,Fibre.lift_wrap,liftAt_eq g]

theorem detect_one {r : Run} {i j : ℕ} {p : Period} {X : Cloud} {c : Plane} {ν : Channel}
    (sp : r.Spaced j) (hx : r.admissible j p X)
    (ht : 0 < r.a.τ) (hs : r.a.τ ≤ 1/1000) (hc : r.a.c ≤ 1/100)
    (hb : 1 < r.a.B) (hij : i < j) (act : c ∈ active r j p X i)
    (cz : 0 < r.a.cz) (le : r.a.cz ≤ r.spacing j)
    (close : sepDist p c ν.1 < discRadius r.a i)
    (fit : ‖centre (r.a.R i) p ν - liftAt p ν.1 c‖ ≤ discRadius r.a i)
    (polar : let Q := rotP (angle (r.a.R i) p ν)
      frob (matrix (r.a.R i) p ν - (Q !₂[r.spacing i,0],Q !₂[0,r.spacing i])) ≤ r.spacing i/100) :
    let Y := keepBits (r.a.topBit i) X
    detect r.a i (r.spacing i) p ν Y = 1 := by
  intro Y
  obtain ⟨u,hu,eq,hit⟩ := trigger_one sp hx ht hs hc hb hij act
  have dom : c ∈ p.domain := by
    obtain ⟨a,ha,e⟩ := mem_image.mp hu
    rw [← eq,← e]
    exact (hx.2.2.2.1 _ ha).1
  obtain ⟨pos,room,_⟩ := disc_room hx hb hij.le cz le
  have lift := disc_lift dom room close
  have lpos : 0 < r.spacing i := by
    have drift := (sp.2 i hij).1
    have top := (Evo.Low.tolerance r.a ht (i+1)).2.2
    have m := (Fibre.tol_bounds ht i).1
    have d := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (Evo.Low.tolerance r.a ht i).2.1.le)
    exact (div_pos_iff_of_pos_right (spacing_pos hx)).mp
      (by linarith only [(abs_le.mp (drift.trans d)).1,top,m,hs])
  let C := centre (r.a.R i) p ν
  have z : ‖ν.1-C‖ ≤ r.a.cz*r.a.R i := by
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (liftAt p ν.1 c) _).trans ?_
    unfold C
    unfold discRadius at fit lift pos
    linarith
  have capc : cap (r.a.cz*r.a.R i) ‖liftAt p ν.1 u.1-C‖ = 1 := by
    rw [eq,norm_sub_rev]
    unfold discRadius at fit pos
    exact Fibre.fall_one (by linarith) (by unfold C; linarith)
  have tilt : r.spacing i/100 < 2*(r.spacing i/100) := by linarith
  unfold discRadius at pos
  unfold detect
  dsimp only
  change cap _ _ * cap _ ‖ν.1-C‖ * (1-∏ x ∈ Y, (1 -
    cap (r.a.cz*r.a.R i) ‖liftAt p ν.1 x.1-C‖ * trigger r.a (r.spacing i) i (support p Y) x)) = 1
  have c₁ : cap _ _ = 1 := show cap (r.spacing i/100)
    (frob (matrix (r.a.R i) p ν - (rotP (angle (r.a.R i) p ν) !₂[r.spacing i,0],
      rotP (angle (r.a.R i) p ν) !₂[0,r.spacing i]))) = 1 from Fibre.fall_one tilt polar
  have c₂ : cap (r.a.cz*r.a.R i) ‖ν.1-C‖ = 1 := Fibre.fall_one (by linarith) z
  rw [c₁,c₂,prod_eq_zero hu]
  · norm_num
  · rw [hit,capc,mul_one,sub_self]

end Orient.Rec
