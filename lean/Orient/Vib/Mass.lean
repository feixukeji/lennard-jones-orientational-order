import Orient.Vib.Extension
import Orient.Vib.Finite

noncomputable section
open LJ Filter Topology MeasureTheory Finset Orient.Concrete
open scoped ENNReal
namespace Orient.Vib

variable {a : Params} {l L : ℝ} {U : Correction} {M : ℕ}

private lemma test_cont (i : Sites M) (s : ℕ) {f : Patch → Plane × Plane}
    (hf : f ∈ tests s) : Continuous fun u : Field M => f (periodic u i) := by
  have p := (Nat.zero_le _).trans_lt i.1.isLt
  have g (v : Lattice) (k : Fin 6) (b : Bool) (j : ℕ) :
      Continuous fun u : Field M => grad (periodic u i ∘ turn k b) j v := by
    simp only [grad,cell,columns,Function.comp_apply,periodic,p,↓reduceDIte]
    fun_prop
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hf
  obtain ⟨k,_,b,_,h⟩ := hf
  rcases h with ⟨v,_,rfl⟩|h
  · exact (g _ _ _ _).sub (g _ _ _ _)
  split at h
  · obtain rfl := List.mem_singleton.mp h
    simp only [columns,Function.comp_apply,periodic,p,↓reduceDIte]
    fun_prop
  contradiction

private lemma test_zero (s : ℕ) {f : Patch → Plane × Plane}
    (hf : f ∈ tests s) : f 0 = 0 := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hf
  obtain ⟨k,_,b,_,h⟩ := hf
  rcases h with ⟨v,_,rfl⟩|h
  · simp [grad,cell,columns]
  split at h
  · obtain rfl := List.mem_singleton.mp h; simp [columns]
  contradiction

lemma wall_meas : Measurable wall := by
  unfold wall
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const) _ measurable_const
  fun_prop

def listCost (a : Params) (i : Sites M) (k : ℕ) (u : Field M) :=
  ((scaled a (periodic u i) 0 k).map wall).sum

set_option maxHeartbeats 600000 in
lemma walls_regular (a : Params) (i : Sites M) (k : ℕ) :
    Measurable (listCost a i k) ∧ ∀ᶠ u in 𝓝 0, listCost a i k u = 0 := by
  let F := fun (f : Patch → Plane × Plane) (u : Field M) =>
    Real.sqrt (2^k) * frob (f (periodic u i))/(a.b*Real.sqrt a.β)
  have r (f) (hf : f ∈ tests (2^k)) :
      Measurable (fun u => wall (F f u)) ∧ ∀ᶠ u in 𝓝 0, wall (F f u) = 0 := by
    have d := test_cont i _ hf
    have c : Continuous (F f) := (continuous_const.mul
      (((d.fst.norm.pow 2).add (d.snd.norm.pow 2)).sqrt)).div_const _
    have z : periodic (0:Field M) i = 0 := by
      funext v; unfold periodic; split <;> rfl
    have e : F f 0 = 0 := by simp [F,z,test_zero _ hf,frob]
    refine ⟨wall_meas.comp c.measurable,?_⟩
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds
      (show F f 0 < 1/2 by rw [e]; norm_num))] with u hu
    rw [wall,ite_eq_left hu.le]
  have w (T : List (Patch → Plane × Plane)) (h : ∀ f ∈ T, f ∈ tests (2^k)) :
      let C := fun u => (T.map fun f => wall (F f u)).sum
      Measurable C ∧ ∀ᶠ u in 𝓝 0, C u = 0 := by
    induction T with
    | nil => exact ⟨measurable_const,.of_forall fun _ => rfl⟩
    | cons f T ih =>
      obtain ⟨a,b⟩ := r f (h f List.mem_cons_self)
      obtain ⟨g,v⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      refine ⟨a.add g,?_⟩
      filter_upwards [b,v] with u hu hv
      rw [List.map_cons,List.sum_cons,hu,hv,zero_add]
  unfold listCost
  simpa only [scaled,lengths,zero_add,List.map_map,Function.comp_def,F] using
    w (tests (2^k)) (fun _ hf => hf)

lemma energy_meas (m : Margin a l) (h : Regular a.η L U) (n M : ℕ) :
    Measurable (convexEnergy a U n l M) := by
  apply ((smooth_energy m h M).continuous.measurable.ennreal_ofReal).add
  exact Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun k _ => (walls_regular a i k).1

lemma energy_finite_near (a : Params) (U : Correction) (n : ℕ) (l : ℝ) (M : ℕ) :
    ∀ᶠ u in 𝓝 (0:Field M), convexEnergy a U n l M u ≠ ⊤ := by
  have w : ∀ᶠ u in 𝓝 (0:Field M), ∀ i : Sites M, ∀ k ∈ range (n+1),
      listCost a i k u = 0 := eventually_all.mpr fun i =>
    (eventually_all_finset _).mpr fun k _ => (walls_regular a i k).2
  filter_upwards [w] with u hu
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.sum_ne_top.mpr fun k hk => (hu i k hk).trans_ne ENNReal.zero_ne_top⟩

lemma density_integrable {K : Field M → ℝ≥0∞} (hk : Measurable K) (hm : 0 < M) :
    Integrable (density K) := by
  have d : Measurable (density K) := by
    apply Measurable.ite (measurableSet_eq_fun hk measurable_const) measurable_const
    have w := hk.ennreal_toReal
    fun_prop
  apply (gauss hm 0).mono' d.aestronglyMeasurable
  refine .of_forall fun u => ?_
  unfold density
  split
  · simp [Real.exp_nonneg]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have p : 0 < (M:ℝ) := by exact_mod_cast hm
  have w := div_le_div_of_nonneg_left
    (show 0 ≤ ∑ i, ‖u i‖^2 by positivity)
    (show 0 < 2*(M:ℝ)^2 by positivity)
    (show 2*(M:ℝ)^2 ≤ 4*(M:ℝ)^2 by nlinarith)
  linarith [ENNReal.toReal_nonneg (a := K u)]

theorem mass_pos (m : Margin a l) (h : Regular a.η L U) (n : ℕ) (hm : 0 < M) :
    0 < ∫ u, density (convexEnergy a U n l M) u := by
  have nn : 0 ≤ density (convexEnergy a U n l M) := by
    intro u; change 0 ≤ density _ _; unfold density; split <;> positivity
  rw [integral_pos_iff_support_of_nonneg nn (density_integrable (energy_meas m h n M) hm)]
  apply Measure.measure_pos_of_mem_nhds (volume : Measure (Field M)) (x := (0:Field M))
  filter_upwards [energy_finite_near a U n l M] with u hu
  simp [Function.mem_support,density,hu]

end Orient.Vib
