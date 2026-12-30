import SunHu.Tempered

/-! Consequences of local convergence for unbounded fixed-window tests.
The moment bounds below are only at a fixed β. -/
open LJ LJ.Local LJ.LowStatement SunHu.Cutoff MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SunHu.Spec

variable {P : Measure Config} {Q : ℕ → Measure Config} {p : Powers} {β μ : ℝ}

def Depends (f : Config → ℝ) := ∃ r, ∀ X Y, Agrees r X Y → f X = f Y
def Uniform (Q : ℕ → Measure Config) (f : Config → ℝ) :=
  ∃ C : ℝ, ∀ j, Integrable f (Q j) ∧ (∫ X, f X ∂Q j) ≤ C

variable {f : Config → ℝ}

theorem capped {P : Measure Config} [IsFiniteMeasure P] (m : Measurable f)
    (p : ∀ X, 0 ≤ f X) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun X => min (f X) u) P := by
  apply (integrable_const u).mono' (m.min measurable_const).aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (p X) hu)]
  exact min_le_right _ _

theorem LocalLimit.cap (l : LocalLimit Q P) (m : Measurable f) (nn : ∀ X, 0 ≤ f X)
    (d : Depends f) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun j => ∫ X, min (f X) u ∂Q j) atTop (𝓝 (∫ X, min (f X) u ∂P)) := by
  obtain ⟨r,h⟩ := d
  exact l _ (m.min measurable_const)
    ⟨u,fun X => by rw [abs_of_nonneg (le_min (nn X) hu)]; exact min_le_right _ _⟩
    ⟨r,fun X Y e => congrArg (fun z => min z u) (h X Y e)⟩

theorem LocalLimit.moment [IsFiniteMeasure P] [∀ j, IsFiniteMeasure (Q j)]
    (l : LocalLimit Q P) (m : Measurable f) (nn : ∀ X, 0 ≤ f X)
    (d : Depends f) {C : ℝ} (h : ∀ j, Integrable f (Q j) ∧ (∫ X, f X ∂Q j) ≤ C) :
    Integrable f P ∧ (∫ X, f X ∂P) ≤ C := by
  have e : ∀ n : ℕ, (∫ X, min (f X) (n:ℝ) ∂P) ≤ C := by
    intro n
    apply le_of_tendsto (l.cap m nn d (Nat.cast_nonneg n))
    exact Eventually.of_forall fun j =>
      (integral_mono (capped m nn (by positivity)) (h j).1
        (fun _ => min_le_left _ _)).trans (h j).2
  let Z (n : ℕ) (X) := ENNReal.ofReal (min (f X) (n:ℝ))
  have v (X) : ENNReal.ofReal (f X) = ⨆ n, Z n X := by
    refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,a⟩ := exists_nat_gt (f X)
    exact le_iSup_of_le n (by unfold Z; rw [min_eq_left a.le])
  have b : (∫⁻ X, ENNReal.ofReal (f X) ∂P) ≤ ENNReal.ofReal C := by
    simp_rw [v]
    rw [lintegral_iSup (f:=Z) (fun _ => (m.min measurable_const).ennreal_ofReal)
      (fun _ _ a _ => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr a)))]
    refine iSup_le fun n => ?_
    have w := ofReal_integral_eq_lintegral_ofReal (capped (P:=P) m nn (Nat.cast_nonneg n))
      (ae_of_all _ fun X => le_min (nn X) (Nat.cast_nonneg n))
    exact w.ge.trans (ENNReal.ofReal_le_ofReal (e n))
  have i : Integrable f P := by
    refine ⟨m.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_of_nonneg (nn _)] using b.trans_lt ENNReal.ofReal_lt_top
  refine ⟨i,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ nn)] at b
  exact (ENNReal.ofReal_le_ofReal_iff ((integral_nonneg nn).trans (h 0).2)).mp b

theorem cap_error {R : Measure Config} [IsFiniteMeasure R] (m : Measurable f)
    (nn : ∀ X, 0 ≤ f X) {C t : ℝ} (ht : 0 < t)
    (i : Integrable (fun X => f X ^ 2) R) (h : (∫ X, f X ^ 2 ∂R) ≤ C) :
    |(∫ X, f X ∂R)-(∫ X, min (f X) t ∂R)| ≤ C/t := by
  have j := ((memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr i).integrable (by norm_num)
  have k := capped (P:=R) m nn ht.le
  rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono k j (fun _ => min_le_left _ _))),
    ←integral_sub j k]
  apply (integral_mono (j.sub k) (i.div_const t) ?_).trans
  · rw [integral_div]
    exact div_le_div_of_nonneg_right h ht.le
  intro X
  change f X - min (f X) t ≤ f X ^ 2/t
  rw [le_div_iff₀ ht]
  rcases le_total (f X) t with a|a
  · rw [min_eq_left a]; nlinarith
  · rw [min_eq_right a]; nlinarith [sq_nonneg (f X-t)]




theorem LocalLimit.mean [IsFiniteMeasure P] [∀ j, IsFiniteMeasure (Q j)]
    (l : LocalLimit Q P) (m : Measurable f) (nn : ∀ X, 0 ≤ f X)
    (d : Depends f) (h : Uniform Q (fun X => f X^2)) :
    Tendsto (fun j => ∫ X, f X ∂Q j) atTop (𝓝 (∫ X, f X ∂P)) := by
  obtain ⟨C,h⟩ := h
  have c := (integral_nonneg (fun X => sq_nonneg (f X))).trans (h 0).2
  obtain ⟨r,d'⟩ := d
  have t := l.moment (m.pow_const (2:ℕ)) (fun X => sq_nonneg (f X))
    ⟨r,fun X Y e => congrArg (·^2) (d' X Y e)⟩ h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let u := 4*(C+1)/ε
  have a : 0 < u := by unfold u; positivity
  have g : C/u < ε/4 := by
    rw [div_lt_iff₀ a]
    unfold u
    field_simp
    linarith
  filter_upwards [(Metric.tendsto_nhds.mp (l.cap m nn ⟨r,d'⟩ a.le)) (ε/2)
    (half_pos he)] with j b
  rw [Real.dist_eq] at b ⊢
  have b₁ := abs_le.mp (cap_error m nn a (h j).1 (h j).2)
  have b₂ := abs_le.mp (cap_error m nn a t.1 t.2)
  have b₃ := abs_lt.mp b
  rw [abs_lt]
  constructor <;> linarith

theorem decay_stationary (s : Stationary P) (hb : Integrable N P) (p : Powers) :
    ∀ᵐ X ∂P, Decays p X := by
  have f : (fun X : Config => X.meas (Local.square 0 1)) =
      fun X => ENNReal.ofReal (N X) := by
    funext X
    rw [N_eq,ENNReal.ofReal_toReal (Low.GB.meas_square_ne_top _ _)]
  have hd : density P ≠ ⊤ := by
    unfold density
    rw [f]
    exact hb.lintegral_lt_top.ne
  have i : Integrable (Low.dcy p.n) := integrable_one_add_norm (by simpa [Plane] using p.n_gt)
  have m := (Low.GB.measurable_dcy p.n).ennreal_ofReal
  have a := intensity_lintegral s hd m
  have b := ENNReal.mul_ne_top hd i.lintegral_lt_top.ne
  rw [←a] at b
  have k := Config.measurable_lintegral measurable_id
    (f:=fun _ : Config => fun z => ENNReal.ofReal (Low.dcy p.n z)) (m.comp measurable_snd)
  filter_upwards [ae_lt_top k b] with X h
  rw [Config.lintegral_meas] at h
  simpa only [id_eq,Decays,ENNReal.toReal_ofReal (Low.dcy_pos _ _).le] using
    ENNReal.summable_toReal h.ne

theorem LocalLimit.gibbs_limit [IsProbabilityMeasure P] (l : LocalLimit Q P)
    (s : ∀ j, Stationary (Q j)) (hb : 0 < β)
    (m : Uniform Q (fun X => N X ^ 2)) (c : Comparison Q p β μ) :
    GibbsState p.m p.n β μ P ∧ Stationary P := by
  let : ∀ j, IsFiniteMeasure (Q j) := fun j => by let := (s j).prob; infer_instance
  obtain ⟨_,t⟩ := m
  have u : Depends (fun X => N X ^ 2) := by
    refine ⟨2,?_⟩
    intro X Y e
    dsimp [N]
    rw [e.points (tile 1) (by simp [tile])]
  obtain ⟨i,_⟩ := l.moment (meas_N.pow_const (2:ℕ)) (fun X => sq_nonneg (N X)) u t
  have stat := l.stationary s
  have d := decay_stationary stat
    (((memLp_two_iff_integrable_sq meas_N.aestronglyMeasurable).mpr i).integrable (by norm_num)) p
  exact ⟨l.dlr (Maximal.tempered stat i) (truncation d hb μ) c,stat⟩

end SunHu.Spec

