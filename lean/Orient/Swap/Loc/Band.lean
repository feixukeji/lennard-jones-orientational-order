import Orient.Swap.Loc.Collar
import Orient.Swap.Loc.StarTest

/-! The quantitative star tests in a middle chart follow from `sewing`.
Only the exclusion of extra neighbours uses the positions outside the chart. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {i j k : ℕ} {p q : Period} {ν : Channel}
  {e : Seam} {v : Lattice}

lemma drift_scale (w : Window) : ∀ᶠ a in table w, a.c ∈ Ioc (0:ℝ) (1/100) := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 24 < 26) 100] with x h
  have t : 0 < x 24 := by linarith
  exact .of_forall fun _ _ _ => ⟨inv_pos.mpr t,show (x 24)⁻¹ ≤ 1/100 by rw [one_div]; gcongr⟩

lemma frozen_drift (d : a.c ∈ Ioc (0:ℝ) (1/100)) (v : a.Valid) (sp : (run a U).Spaced j)
    (h : i ≤ j) :
    |(run a U).spacing i - (run a U).spacing j| ≤ (run a U).spacing j*a.τ/100 := by
  have l := (spacing_range v sp (le_refl j)).1
  have t := v.2.2.2.2.2.2.1
  rcases h.eq_or_lt with rfl|hi
  · rw [sub_self,abs_zero]; positivity
  have inc : a.tol (i+1)-a.tol i ≤ a.τ := by
    have b (k : ℕ) : 0 ≤ a.τ/8*(1-1/(k+1:ℝ)) ∧ a.τ/8*(1-1/(k+1:ℝ)) ≤ a.τ/8 := by
      have e : 0 ≤ 1-1/(k+1:ℝ) :=
        sub_nonneg.mpr (div_le_one (by positivity) |>.mpr (by simp))
      exact ⟨mul_nonneg (by positivity) e,mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (by positivity))⟩
    unfold Params.tol
    linarith [(b i).1,(b (i+1)).2]
  have b := (sp.2 i hi).1
  rw [div_sub_one l.ne',abs_div,abs_of_pos l] at b
  have h' := (div_le_iff₀ l).mp (b.trans
    ((mul_le_mul_of_nonneg_left inc d.1.le).trans (mul_le_mul_of_nonneg_right d.2 t.le)))
  linarith

lemma seam_edge (c : a.Cold) (he : e ∈ (run a U).seams j p ν)
    (hv : v ∈ supplied (a.R j) e.oldCore e.periodic) (i : Fin 6)
    (hw : v+eu i ∈ supplied (a.R j) e.oldCore e.periodic) :
    let r := run a U
    let Y := seamField r j p ν e
    ‖Y (v+eu i)-Y v - basis (r.spacing j) (angle (a.R j) p ν) i‖ ≤ r.spacing j*a.τ/1000 := by
  intro r Y
  have edge := he.1.2.2.2.2.2.2 _ hv _ hw 0 (by
    rw [smul_zero,add_zero,add_sub_cancel_left]
    exact Rigid.hex_one.mpr ⟨i,rfl⟩)
  have b := Real.sqrt_pos.mpr c.1
  have move : motion (a.R j) (r.spacing j) p ν (v+eu i)-motion (a.R j) (r.spacing j) p ν v =
      basis (r.spacing j) (angle (a.R j) p ν) i := by
    simp only [motion,basis,add_sub_add_left_eq_sub,triPoint_add,map_add,add_sub_cancel_left]
  rw [← move]
  change ‖physical a j (r.spacing j) p ν e.field (v+eu i) - physical a j (r.spacing j) p ν
    e.field v - _‖ ≤ _
  rw [physical,physical,add_sub_add_comm,add_sub_cancel_left,← smul_sub,← map_sub,norm_smul,
    LinearIsometryEquiv.norm_map,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ b,
    norm_sub_rev]
  exact edge.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) b.le)

def ClearMiddle (r : Run) (j : ℕ) (p q : Period) (ν : Channel) :=
  ∀ e ∈ r.seams j p ν, (e.periodic = false ∨ e.oldCore = true) →
    let b := seamPeriod p q e
    ∀ v, midRoot (r.a.R j) v → ∀ w, hex w ≤ 4*r.a.scale j →
      let Y := centredField b (seamField r j p ν e) v
      NoExtra (r.spacing j) (support b (seamCloud ν e)) (Y w) (fun i => Y (w+eu i))

theorem physical_charts (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (c : a.Cold) (ts : TestScale a) (d : a.c ∈ Ioc (0:ℝ) (1/100)) (sp : (run a U).Spaced j)
    (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (clear : ClearMiddle (run a U) j p q ν) :
    PhysicalCharts (run a U) j p q ν := by
  intro e he kind b Y u m k hk
  change k ≤ a.topBit j at hk
  obtain ⟨inj,maps⟩ := seam_patch rs n ref ha he kind m hk
  refine ⟨by simp [centredField],inj,maps,fun w hw => ?_⟩
  have h : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  have tiny : hex w ≤ 4*a.scale j :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
  refine star_perfect (lo := a.τ) (hi := 2*a.τ) (θ := angle (a.R j) p ν) (spacing_range v sp le_rfl).1
    (spacing_range v sp h).1 ts.τ (frozen_drift d v sp h) ?_
    (clear e he kind u m w tiny) (by linarith [ts.τ.1]) (by linarith [ts.τ.1])
  intro i
  dsimp only [centredField]
  rw [add_sub_add_right_eq_sub,← add_assoc]
  exact seam_edge c he (chart_inside rs n hk m (hw.trans (Nat.le_succ _))) i
    (by rw [add_assoc]; exact chart_inside rs n hk m (hex_edge hw i))

end Orient.Swap
