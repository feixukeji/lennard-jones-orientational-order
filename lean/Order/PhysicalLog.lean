import Order.MeshFlow
import Order.ShortTravel

/-! A local logarithmic estimate in the physical plane. Taking norms
before sampling also bounds the intrinsic field relative to any pin. -/
noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open Concrete

def meshFactor (D : ℝ) := 8*(1+log (10*(1+D)))*(53^2*261^2)

lemma meshFactor_one {D : ℝ} (hd : 0 ≤ D) : 1 ≤ meshFactor D := by
  have h := log_nonneg (by linarith : 1 ≤ 10*(1+D))
  unfold meshFactor
  linarith only [h]

variable {b : Record} {p : Period} {y : b.Space} {l D : ℝ} {a : Params}
    {E : Fin b.free → ℝ} {X : b.Label → ℝ}

namespace Net
variable (G : Net b p y l a.analytic)

include G in
theorem scalar_log (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (he : ∀ i, 0 ≤ E i) (zero : ∀ i, X (.inl i) = 0)
    (localBound : ∀ i j, sepDist p (b.pos y j) (y i) < 4*l → (X j-X (.inr i))^2 ≤ E i)
    (i : Fin b.free) (j : b.Label) (dist : sepDist p (b.pos y j) (y i) ≤ D*l) :
    (X j-X (.inr i))^2 ≤ meshFactor D * localSum p y E (y i) ((3*D+5)*l) := by
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_left ((p.sep_nonneg _ _).trans dist) hl
  have sum : 0 ≤ localSum p y E (y i) ((3*D+5)*l) := localSum_nn he _
  by_cases short : sepDist p (b.pos y j) (y i) < 4*l
  · refine (localBound i j short).trans (le_trans ?_
      (le_mul_of_one_le_left sum (meshFactor_one hd)))
    unfold localSum
    rw [← sum_filter]
    apply single_le_sum (f := E) (fun _ _ => he _)
    exact mem_filter.mpr ⟨mem_univ _,by rw [p.sep_self]; positivity⟩
  have near := lt_of_le_of_lt (le_min dist (Rec.diameter p _ _))
    (lt_add_of_pos_right _ hl)
  obtain ⟨v,hv⟩ := p.sep_approx near
  let z := b.pos y j + p.shift v
  have bound : ‖z-y i‖ < min (D*l) (2*p.L)+l := by
    rw [show z = _ from rfl,add_sub_right_comm]
    exact hv
  have size : ‖z-y i‖ ≤ D*l+l := bound.le.trans (add_le_add (min_le_left ..) le_rfl)
  have small : ‖z-y i‖ ≤ 3*p.L := bound.le.trans
    ((add_le_add (min_le_right ..) low).trans_eq (by ring))
  have big : l/2 ≤ ‖z-y i‖ := by
    unfold z
    rw [add_sub_right_comm]
    exact le_trans (by linarith only [hl,not_lt.mp short]) (p.sep_le _ _ _)
  have stop : sepDist p (b.pos y j) z = 0 := by
    simpa only [p.shift_zero,add_zero,p.sep_self] using p.sep_shift (b.pos y j) (b.pos y j) 0 v
  have f := G.two_meshes hl low hq buf ok he zero localBound (.inr i) j
    (p.sep_self (y i)) stop big small (by linarith only [size] : 3*‖z-y i‖+2*l ≤ (3*D+5)*l)
  have lg : log (10*‖z-y i‖/l) ≤ log (10*(1+D)) :=
    log_le_log (by have := (half_pos hl).trans_le big; positivity)
      ((div_le_iff₀ hl).mpr (by linarith only [size]))
  unfold meshFactor
  rw [mul_assoc _ (53^2*261^2 : ℝ)]
  exact f.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl lg) (by norm_num)) (by positivity))

lemma localCost_nn (phys : Bool) (u : b.Space) (i : Fin b.free) :
    0 ≤ G.localCost phys u i := sum_nonneg fun _ _ => sq_nonneg _

theorem physical_log (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (u : b.Space) (i : Fin b.free) (j : b.Label) (dist : sepDist p (b.pos y j) (y i) ≤ D*l) :
    ‖value b u j - u i‖^2 ≤
      meshFactor D * localSum p y (G.localCost true u) (y i) ((3*D+5)*l) := by
  let X (k : b.Label) := ‖value b u k - u i‖ - ‖u i‖
  have zero (k : Fin b.fixed) : X (.inl k) = 0 := by simp [X,value]
  have fee (k : Fin b.free) (m : b.Label) (near : sepDist p (b.pos y m) (y k) < 4*l) :
      (X m-X (.inr k))^2 ≤ G.localCost true u k := by
    have e := abs_norm_sub_norm_le (value b u m - u i) (u k - u i)
    rw [sub_sub_sub_cancel_right] at e
    rw [show X m-X (.inr k) = ‖value b u m-u i‖ - ‖u k-u i‖ from sub_sub_sub_cancel_right ..,
      ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) e 2).trans
      (G.short_physical hl hq tc buf ok card u k m near)
  have h := G.scalar_log hl low hq (by omega) ok (G.localCost_nn true u) zero fee i j dist
  simpa [X,value] using h

theorem pin_log (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (phys : Bool) (u : b.Space) (i : Fin b.free) (j : Fin b.fixed)
    (dist : sepDist p (b.pin j) (y i) ≤ D*l) :
    ‖u i‖^2 ≤ meshFactor D * localSum p y (G.localCost phys u) (y i) ((3*D+5)*l) := by
  have h := G.scalar_log (X := fun k => ‖value b u k‖) hl low hq (by omega) ok
    (G.localCost_nn phys u) (by simp [value]) (G.short_travel hl hq tc buf ok card phys u)
    i (.inl j) dist
  simpa [value] using h

end Net
end Orient.Vib.Pinned
