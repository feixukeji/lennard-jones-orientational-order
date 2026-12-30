import SunHu.Crowding
import SunHu.PeriodCost

/-! The unit-cell estimate depends linearly on a weighted count.
No uniform bounds on moments of the exterior are assumed. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Topology Finset Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

variable {p : Powers} {c : Cell} {β μ C : ℝ} {U : Window} {X : Config}

theorem inside_unit (r : 40 ≤ c.R) : (tile 1).carrier ⊆ c.W.carrier :=
  (tile 1).bounded.trans ((Metric.closedBall_subset_closedBall
    (by change 2*1 ≤ c.R/4; linarith)).trans c.inside)

theorem local_field (p : Powers) :
    ∃ D : ℝ, 0 < D ∧ ∀ Y, Good Y →
      ∀ z ∈ (tile 1).carrier, -D*load Y ≤ field p Y z := by
  obtain ⟨B,b,e⟩ := GB.V_ge p.n_gt p.hm
  let D := B*(1+2)^p.n
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D,dp,?_⟩
  intro Y g z hz
  have r : ‖z‖ ≤ 2 := by simpa using norm_le_of_square (L:=1) hz
  have h (y : Y.1) : -D*dcy 3 y.val ≤ p.potential ‖z-y.val‖ := by
    apply le_trans _ (e _)
    rw [neg_mul,neg_le_neg_iff]
    unfold D
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ b.le
    apply (dcy_shift p.n_pos.le zero_le_two r y.val).trans
    exact mul_le_mul_of_nonneg_left (dcy_mono (by linarith [p.hn]) _) (by positivity)
  unfold load field
  rw [←tsum_mul_left]
  exact Summable.tsum_le_tsum h (Summable.mul_left _ g)
    (Decays.vsum _ (good_decay p g).1 z)

theorem image_lower_unit (g : ImageBound p C) (cp : 0 < C)
    (r : 40 ≤ c.R) (d : Division c.W U (tile 1))
    (sub : X.1 ⊆ c.W.carrier) :
    -8*C*load X*N X-C*N X^2 ≤
      pairs p c.R ((tile 1).points X) (U.points X) + correction p c.R (tile 1) X := by
  let A := (tile 1).points X
  let B := U.points X
  have t (x) (hx : x ∈ A) : 20*‖x‖ ≤ c.R := by
    have a := (tile 1).bounded ((Window.mem_points _ _ _).mp hx).2
    rw [mem_closedBall_zero_iff] at a
    change ‖x‖ ≤ 2*1 at a
    linarith
  have y (x) (hx : x ∈ A) := sub ((Window.mem_points _ _ _).mp hx).1
  have z (x) (hx : x ∈ B) := sub ((Window.mem_points _ _ _).mp hx).1
  have l : 20 ≤ c.R := by linarith
  have b := pairs_bound g l t z
  have a := pairs_bound g l t y
  have inc : B ⊆ c.W.points X := by rw [(d.points X).1]; exact subset_union_left
  have k := (Nat.cast_le.mpr (card_le_card inc)).trans (size_bound l Set.Subset.rfl sub)
  have rp := c.pos
  have u : (B.card:ℝ)*(C/c.R^6) ≤ 8*C*load X := by
    apply (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ C/c.R^6)).trans
    have n := load_pos X
    have f := one_le_pow₀ (by linarith : 1 ≤ c.R) (n:=3)
    rw [show (2*c.R)^3*load X*(C/c.R^6) = 8*C*load X/c.R^3 by field_simp;ring]
    exact div_le_self (by positivity) f
  have v := div_le_self cp.le (one_le_pow₀ (by linarith : 1 ≤ c.R) (n:=6))
  have f := (abs_le.mp (b.trans (mul_le_mul_of_nonneg_left u (by positivity)))).1
  have w := (abs_le.mp (a.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left v (by positivity)) (by positivity)))).1
  change -8*C*load X*(A.card:ℝ)-C*(A.card:ℝ)^2 ≤
    pairs p c.R A B + pairs p c.R A A/2
  linarith [mul_nonneg cp.le (sq_nonneg (A.card:ℝ))]




theorem cost_load (p : Powers) {β : ℝ} (hb : 0 < β) (μ : ℝ) :
    ∃ a B D K : ℝ, 0 < a ∧ 0 < B ∧ 0 < D ∧ 0 < K ∧
      ∀ c : Cell, 40 ≤ c.R → ∀ U, Division c.W U (tile 1) → ∀ X : Config, Good X →
        a*N X^2 ≤ max (expense p c.R β μ U (tile 1) (X.inn c.W.carrier)) 0/β +
          B + D*load X + K*N X := by
  obtain ⟨a,B,ap,bp,ground⟩ := Moments.cell_cubic p
  obtain ⟨D,dp,field⟩ := local_field p
  obtain ⟨K,kp,images⟩ := image_bound p
  refine ⟨a,B+|μ|,D+8*K,K,ap,by positivity,by positivity,kp,?_⟩
  intro c r U d X good
  let Y := X.inn c.W.carrier
  let Z := Y.out (tile 1).carrier
  let cost := max (expense p c.R β μ U (tile 1) Y) 0/β
  have cn : N Y = N X := by
    unfold N
    have a : (tile 1).points Y = (tile 1).points X := by
      ext x
      simp only [Y,Window.mem_points,Config.inn_carrier,Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,inside_unit r h.2⟩,h.2⟩⟩
    rw [a]
  obtain ⟨gy,ly⟩ := good_sub (Y:=Y) good (fun _ e => e.1)
  obtain ⟨gz,lz⟩ := good_sub (Y:=Z) gy (fun _ e => e.1)
  have o (x) (e : x ∈ (tile 1).points Y) :
      -D*load X ≤ Cutoff.field p Z x := by
    exact (mul_le_mul_of_nonpos_left (lz.trans ly) (by linarith : -D ≤ 0)).trans
      (field _ gz _ ((Window.mem_points _ _ _).mp e).2)
  have i : N Y*(-D*load X) ≤ ∑ x ∈ (tile 1).points Y, Cutoff.field p Z x := by
    simpa only [N,sum_const,nsmul_eq_mul] using sum_le_sum o
  have t := image_lower_unit images kp r d (X:=Y) (fun _ e => not_not.mp e.2)
  have j := mul_le_mul_of_nonpos_left ly
    (show -8*K*N Y ≤ 0 by have := count_nonneg Y; linarith [mul_nonneg kp.le this])
  have l : (Cutoff.energy p (tile 1) Y + pairs p c.R ((tile 1).points Y) (U.points Y)
      + correction p c.R (tile 1) Y - μ*N Y) ≤ cost := by
    unfold cost
    rw [le_div_iff₀ hb,mul_comm]
    exact le_max_left _ _
  have y : a*(N Y)^3 ≤ cost + (B+|μ|+(D+8*K)*load X+K*N Y)*N Y := by
    unfold Cutoff.energy at l
    unfold Z at i
    linarith [ground Y,mul_le_mul_of_nonneg_right (le_abs_self μ) (count_nonneg Y)]
  have n : 0 ≤ cost := div_nonneg (le_max_right _ _) hb.le
  change a*N X^2 ≤ cost + (B+|μ|) + (D+8*K)*load X + K*N X
  rw [←cn]
  rcases Nat.eq_zero_or_pos ((tile 1).points Y).card with e|e
  · have z : N Y = 0 := by simp [N,e]
    rw [z]
    have h := load_pos X
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    positivity
  · have u : 1 ≤ N Y := by unfold N; exact_mod_cast e
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le u)
    linarith [le_mul_of_one_le_right n u]

end SunHu.Period

