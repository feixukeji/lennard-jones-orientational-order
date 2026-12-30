import Orient.Vib.Mass
import Orient.Design.Timing

/-! The complete-crystal part of Proposition 4.3 from the mass comparison
and branch stability. The reference-root inclusion is non-circular. -/
noncomputable section
open LJ LJ.Exp Filter Topology Set MeasureTheory Orient.Concrete
open scoped ENNReal
namespace Orient.Vib

lemma margins (w : Window) : ∀ᶠ a in table w, a.Valid → a.Cold →
    ∀ x ∈ spacings a, Margin a x := by
  obtain ⟨B,h⟩ := interval w
  let K := max 1 B
  have p : 0 < K := lt_max_of_lt_left one_pos
  have u : 0 < 1/(2*K) := by positivity
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u)]
    with η hη e
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 3 < 26) 8] with f hf
  refine .of_forall fun β t _ _ c x hx => ?_
  obtain ⟨y,hy,rfl⟩ := hx
  have a := (h K (le_max_right _ _)).pos y hy
  have b : η < 1/(2*K) := e
  refine ⟨hη,?_,c.1,inv_pos.mpr (show 0 < f 3 by linarith),?_⟩
  · change 2*η < ell w.m w.n y
    apply lt_of_mul_lt_mul_left _ p.le
    linarith [(lt_div_iff₀ (by positivity)).mp b]
  · change (f 3)⁻¹ ≤ 1/8
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hf.le

variable {a : Params} {U : Correction} {j : ℕ}

lemma size (ha : Numeric a) (j : ℕ) :
    a.M 0 ≤ a.M j ∧ 100*2^a.topBit j ≤ a.M j ∧ 0 < a.M j := by
  have p := R_pos ha j
  have w : (1:ℝ) ≤ a.R j := by exact_mod_cast p
  have t := Real.one_le_rpow w (by norm_num : (0:ℝ) ≤ 3/4)
  have u := Nat.pow_log_le_self 2 (Nat.ne_of_gt ((Nat.one_le_floor_iff _).mpr t))
  have le : 2^a.topBit j ≤ a.R j := by
    apply u.trans
    have b := Real.rpow_le_rpow_of_exponent_le w (by norm_num : (3/4:ℝ) ≤ 1)
    rw [Real.rpow_one] at b
    exact_mod_cast (Nat.floor_le (by positivity)).trans b
  refine ⟨Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (show 0 < a.B by linarith [ha.base]) (Nat.zero_le j))),
    Nat.mul_le_mul_left 100 le, Nat.mul_pos (by decide) p⟩

private lemma pressure_estimate {r : Run} (c : r.a.Cold) (hp : 0 < r.a.M j)
    (Z : ℝ) (z : 0 < Z)
    (d : |r.F j (r.spacing j)-r.site (r.zeroBit j) (r.spacing j) -
      Real.log Z/(r.a.M j:ℝ)^2| ≤ error r.a.C (r.a.M j)) :
    let b := (r.a.M j:ℝ)^2 * (r.a.β*(r.a.μ-eT r.a.w.m r.a.w.n (r.tRef j)) +
      r.site (r.zeroBit j) (r.spacing j) - Real.log r.a.β)
    Real.exp (r.pressure j-r.a.logErr j) ≤ Real.exp b * Z := by
  intro b
  have p : 0 < (r.a.M j:ℝ)^2 := by positivity
  have w := mul_le_mul_of_nonneg_right (abs_le.mp d).2 p.le
  rw [sub_mul,div_mul_cancel₀ _ p.ne',error,div_mul_cancel₀ _ p.ne'] at w
  rw [← Real.exp_log z,← Real.exp_add,Real.exp_le_exp]
  unfold Run.pressure Params.logErr b
  linarith [mul_nonneg c.2.1.le (div_nonneg c.1.le p.le)]

theorem ideal_lower (v : a.Valid) (c : a.Cold) (ha : Numeric a)
    (m : ∀ x ∈ spacings a, Margin a x)
    (t : TorusControl (D.run a U) (spacings a)) (h : (D.run a U).Input j) :
    let r := D.run a U
    ENNReal.ofReal (Real.exp (r.pressure j-r.a.logErr j)) ≤ r.ideal j := by
  let r := D.run a U
  let l := r.spacing j
  let K := r.complete j l (a.M j)
  let Z := ∫ u, density K u
  have mem := ref_mem a U v j
  obtain ⟨hm,hk,hp⟩ := size ha j
  have ref := zero_input (r := r) v h j le_rfl
  have w : TraceBound (r.massLog j l) a.C (a.M j) :=
    t _ ref (a.topBit j) l mem _ hm hk
  have g : Tendsto (r.massLog j l) atTop (𝓝 (limUnder atTop (r.massLog j l))) :=
    mass_limit (t.eventually ref (a.topBit j) mem)
  have d := limit_error w g
  obtain ⟨L,_,reg,_⟩ := ref.1
  have z : 0 < Z := mass_pos (m l mem) reg (a.topBit j) hp
  have b := pressure_estimate (r := r) (j := j) c hp Z z (by
    rw [Run.F,add_sub_cancel_left]; exact d)
  exact (ENNReal.ofReal_le_ofReal b).trans (pin_integral K
    (energy_shift a (r.zeroBit j) (a.topBit j) l) (pin_nonempty (R_pos ha j)) _)

theorem free_energy (v : a.Valid) (c : a.Cold) (ha : Numeric a)
    (m : ∀ x ∈ spacings a, Margin a x)
    (t : TorusControl (D.run a U) (spacings a)) (s : Stability (D.run a U))
    (h : (D.run a U).Input j) : FreeEnergy (D.run a U) j := by
  let r := D.run a U
  obtain ⟨w,d⟩ := history_bound (r := r) v c h s
  exact ⟨fun i hi x hx => ⟨(w i hi).diff x hx,(w i hi).bound x hx,(w i hi).lip x hx⟩,
    d,history_mass t v h,ideal_lower v c ha m t h,ideal_finite v c ha U j⟩

end Orient.Vib
