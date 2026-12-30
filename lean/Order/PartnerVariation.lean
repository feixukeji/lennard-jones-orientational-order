import Order.AcrossHoles

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

theorem shell_variation (w : Window) :
    ∃ A > 0, ∀ᶠ a in table w, ∀ {T : ℝ}, 1 ≤ T → ∀ {b : Record} {p : Period}
      {y : b.Space} {S : Shell b}, S.valid p y T →
      ContDiff ℝ 2 (S.energy a p y) ∧ ∀ u v : b.Space,
        |Mod.D₂ (S.energy a p y) u v v| ≤
          A/T^8*(∑ e ∈ S.pairs, ‖jump b e.1 e.2 v‖^2) := by
  obtain ⟨C, hC, ideal⟩ := Mod.ideal_bound w one_pos
  obtain ⟨r, hr, perturb⟩ := Mod.pair_perturbation w one_pos one_pos
  have params : ∀ᶠ a in table w, a.w = w ∧ Margin a 1 ∧ a.pairTol ≤ r := by
    apply table_iff.mpr
    refine .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (one_pos : (0:ℝ) < 1)))] with η hp small
    intro L _ Ct _ ct _
    have ht : 0 < min r (1/8) := by positivity
    filter_upwards [knobs_large (by decide : 3 < 26) (min r (1/8))⁻¹] with f hf
    have tol : (f 3)⁻¹ ≤ min r (1/8) :=
      (inv_anti₀ (inv_pos.mpr ht) hf.le).trans_eq (inv_inv _)
    filter_upwards [eventually_gt_atTop 0] with β hb
    intro t _
    exact ⟨rfl, ⟨hp, show 2*η < 1 by linarith only [show η < 1/2 from small], hb,
      inv_pos.mpr ((inv_pos.mpr ht).trans hf), (le_min_iff.mp tol).2⟩, (le_min_iff.mp tol).1⟩
  refine ⟨(1+C)/2, by positivity, ?_⟩
  filter_upwards [params] with a ha
  obtain ⟨hw, m, small⟩ := ha
  intro T hT b p y S valid
  let Z := S.displacement p y
  let J (e : b.Label × b.Label) := jump b e.1 e.2
  have base (e) (he : e ∈ S.pairs) : 1 ≤ ‖Z e‖ := hT.trans (valid e he).2.1.1
  have reg (e) (he : e ∈ S.pairs) : ContDiff ℝ 2 (pair a (Z e)) :=
    (pair_smooth m (base e he)).of_le (by norm_num)
  have sm : ContDiff ℝ 2 (S.energy a p y) := by
    unfold Shell.energy
    apply ContDiff.div_const
    refine ContDiff.sum fun e he => contDiff_const.mul ?_
    exact (reg e he).comp ((jump_smooth e.1 e.2).of_le (by norm_num))
  refine ⟨sm, fun u v => ?_⟩
  have each (e) (he : e ∈ S.pairs) :
      Mod.Line (fun t : ℝ => pair a (Z e) (J e (u+t • v)))
        (fderiv ℝ (pair a (Z e)) (J e u) (J e v))
        (Mod.D₂ (pair a (Z e)) (J e u) (J e v) (J e v)) := by
    simp only [J, jump_linear]
    exact Mod.Line.along (reg e he).contDiffAt _
  have second : Mod.D₂ (S.energy a p y) u v v =
      (∑ e ∈ S.pairs, S.weight e.1 e.2 *
        Mod.D₂ (pair a (Z e)) (J e u) (J e v) (J e v))/2 := by
    have total := Mod.Line.sum (s := S.pairs) fun e he => (each e he).scale (S.weight e.1 e.2)
    rw [← (Mod.Line.along (sm.contDiffAt (x := u)) v).second.deriv]
    unfold Shell.energy
    simpa only [J, Z, div_eq_inv_mul] using (total.scale (2:ℝ)⁻¹).second.deriv
  rw [second, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_right_comm,
    div_mul_eq_mul_div, mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  have wt := (valid e he).1
  rw [abs_mul, abs_of_nonneg wt.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) wt.2).trans ?_
  have err := perturb a hw m.beta ⟨m.tol, small⟩ (Z e) (base e he) (J e u) (J e v)
  rw [(Mod.Line.along ((reg e he).contDiffAt (x := J e u)) (J e v)).second.deriv] at err
  have tri := abs_sub_le (Mod.D₂ (pair a (Z e)) (J e u) (J e v) (J e v))
    (Mod.ideal w (Z e) (J e v)) 0
  rw [sub_zero, sub_zero] at tri
  refine tri.trans ((add_le_add err (ideal _ (base e he) (J e v))).trans ?_)
  rw [← add_mul, ← add_div]
  have pos := zero_lt_one.trans_le hT
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ pos.le (valid e he).2.1.1 8)) (sq_nonneg _)

end Orient.Vib.Pinned
