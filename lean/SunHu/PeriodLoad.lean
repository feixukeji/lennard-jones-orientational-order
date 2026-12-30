import SunHu.PeriodCell

/-! An integrable envelope that controls both the discarded field
and the number of image sources in a period. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Real Set Topology
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

def load (X : Config) := ∑' y : X.1, dcy 3 y.val
def Good (X : Config) := Summable (fun y : X.1 => dcy 3 y.val)

theorem load_pos (X) : 0 ≤ load X := tsum_nonneg fun _ => (dcy_pos _ _).le
theorem load_meas : Measurable load := meas_series measurable_id
  (f:=fun _ y => dcy 3 y) ((GB.measurable_dcy _).comp measurable_snd)

theorem good_ae {P : Measure Config} (s : Stationary P) (m : Integrable N P) :
    ∀ᵐ X ∂P, Good X := by
  have hd : density P ≠ ⊤ := by
    have e (X : Config) : X.meas (Local.square 0 1) = ENNReal.ofReal (N X) := by
      rw [N_eq,ENNReal.ofReal_toReal (GB.meas_square_ne_top _ _)]
    unfold density
    simp_rw [e]
    exact m.lintegral_lt_top.ne
  have i : Integrable (dcy 3) := integrable_one_add_norm (by norm_num [Plane])
  have a := (GB.measurable_dcy 3).ennreal_ofReal
  have b := ENNReal.mul_ne_top hd i.lintegral_lt_top.ne
  rw [←intensity_lintegral s hd a] at b
  have k := Config.measurable_lintegral measurable_id
    (f:=fun _ : Config => fun z => ENNReal.ofReal (dcy 3 z)) (a.comp measurable_snd)
  filter_upwards [ae_lt_top k b] with X h
  rw [Config.lintegral_meas] at h
  simpa only [id_eq,Good,ENNReal.toReal_ofReal (dcy_pos _ _).le] using
    ENNReal.summable_toReal h.ne

theorem load_mean {Q : ℕ → Measure Config} (s : ∀ j, Stationary (Q j)) (m : Uniform Q N) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, Integrable load (Q j) ∧ (∫ X, load X ∂Q j) ≤ M := by
  obtain ⟨C,h⟩ := m
  refine ⟨max 1 (C * ∫ x, dcy 3 x),lt_max_of_lt_left one_pos,?_⟩
  intro j
  obtain ⟨i,e⟩ := dcy_integral (s j) (h j).1 3 (by norm_num)
  refine ⟨i,le_max_of_le_right ?_⟩
  unfold load
  rw [e]
  exact mul_le_mul_of_nonneg_right (h j).2 (integral_nonneg (fun x => (dcy_pos _ _).le))

variable {X Y : Config}

theorem good_sub (g : Good X) (h : Y.1 ⊆ X.1) : Good Y ∧ load Y ≤ load X := by
  have s : Good Y := Summable.comp_injective (f:=fun y : X.1 => dcy 3 y.val) g
    (i:=Set.inclusion h) (Set.inclusion_injective h)
  exact ⟨s,Summable.tsum_le_tsum_of_inj (Set.inclusion h) (Set.inclusion_injective _)
    (fun _ _ => (dcy_pos _ _).le) (fun _ => le_rfl) s g⟩

theorem good_decay (p : Powers) (g : Good X) :
    Decays p X ∧ tailSum p X ≤ load X := by
  have t (x : X.1) : dcy p.n x.val ≤ dcy 3 x.val :=
    dcy_mono (by linarith [p.hn]) _
  have d : Decays p X := Summable.of_nonneg_of_le (fun _ => (dcy_pos _ _).le) t g
  exact ⟨d,Summable.tsum_le_tsum t d g⟩

theorem good_finite (h : X.1.Finite) : Good X := by
  let := h.fintype
  exact (hasSum_fintype _).summable

theorem load_points (W : Window) (h : X.1 ⊆ W.carrier) :
    load X = ∑ y ∈ W.points X, dcy 3 y := by
  have a := (W.points X).hasSum (dcy 3)
  rw [Window.coe_points,inter_eq_left.mpr h] at a
  exact a.tsum_eq

theorem size_bound {c : Cell} (hr : 20 ≤ c.R) {U : Window}
    (h : U.carrier ⊆ c.W.carrier) (t : X.1 ⊆ U.carrier) :
    ((U.points X).card:ℝ) ≤ (2*c.R)^3*load X := by
  rw [load_points U t,Finset.mul_sum]
  have u (x) (m : x ∈ U.points X) : 1 ≤ (2*c.R)^3*dcy 3 x := by
    have a := c.outside x (h ((Window.mem_points _ _ _).mp m).2)
    have b : 1+‖x‖ ≤ 2*c.R := by linarith
    rw [dcy,rpow_neg (by positivity),show (1+‖x‖)^(3:ℝ) = (1+‖x‖)^3 by norm_num,
      ←div_eq_mul_inv,one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by positivity) b _
  simpa using Finset.sum_le_sum u

end SunHu.Period

