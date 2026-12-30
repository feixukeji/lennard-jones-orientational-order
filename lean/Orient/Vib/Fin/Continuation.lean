import Orient.Vib.Fin.Regularize
import Orient.Vib.Fin.WallLimit

/-! Actual complete torus walls, with their prescribed multiplicities.
The scalar cutoff index is independent of the top active scale. -/
noncomputable section
open LJ Filter Topology Real Finset Orient.Concrete
open scoped ENNReal
namespace Orient.Vib.FinVol

variable {M : ℕ} {a : Params} {x L : ℝ} {U : Correction}

def active (a : Params) (n top : ℕ) (u : Field M) :=
  ∑ i, ∑ k ∈ range (top+1),
    ((scaled a (periodic u i) 0 k).map (Radial.cut (Radial.join n))).sum

def continued (a : Params) (U : Correction) (top : ℕ) (x : ℝ) (n : ℕ) (u : Field M) :=
  smoothEnergy a U x u + active a n top u

private lemma test_smooth (i : Sites M) (s : ℕ) {f : Patch → Plane × Plane}
    (hf : f ∈ tests s) : ContDiff ℝ 2 fun u : Field M => f (periodic u i) := by
  have p := (Nat.zero_le _).trans_lt i.1.isLt
  have g (v : Lattice) (k : Fin 6) (b : Bool) (j : ℕ) :
      ContDiff ℝ 2 fun u : Field M => grad (periodic u i ∘ turn k b) j v := by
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

lemma smooth_radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Plane × Plane} (hg : ContDiff ℝ 2 g) (n : ℕ) (s t : ℝ) :
    ContDiff ℝ 2 fun u => Radial.cut (Radial.join n) (s*frob (g u)/t) := by
  let p := fun u => ‖(g u).1‖^2 + ‖(g u).2‖^2
  have h : ContDiff ℝ 2 p := (hg.fst.norm_sq (𝕜 := ℝ)).add (hg.snd.norm_sq (𝕜 := ℝ))
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases e : p u = 0
  · have c : Continuous (fun v => s*frob (g v)/t) :=
      (continuous_const.mul h.continuous.sqrt).div_const _
    have z : s*frob (g u)/t = 0 := by
      change s * √(p u) / t = 0
      rw [e,Real.sqrt_zero,mul_zero,zero_div]
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds (show s*frob (g u)/t < 1/2 by
      rw [z]; norm_num))] with v hv
    rw [Radial.cut,ite_eq_left (by linarith [(Radial.join_mem n).1]),Radial.flat hv.le]
  exact (Radial.smooth (Radial.join_mem n).2).contDiffAt.comp u
    ((contDiffAt_const.mul (h.contDiffAt.sqrt e)).div_const _)

lemma active_smooth (a : Params) (n top : ℕ) :
    ContDiff ℝ 2 (active a n top (M := M)) := by
  unfold active
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro k _
  let F := fun (f : Patch → Plane × Plane) (u : Field M) =>
    Radial.cut (Radial.join n) (√(2^k) * frob (f (periodic u i))/(a.b*√a.β))
  have g (l : List (Patch → Plane × Plane)) (hl : ∀ f ∈ l, f ∈ tests (2^k)) :
      ContDiff ℝ 2 fun u => (l.map fun f => F f u).sum := by
    induction l with
    | nil => exact contDiff_const
    | cons f l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (smooth_radial (test_smooth i _ (hl f List.mem_cons_self)) n _ _).add
        (ih fun _ he => hl _ (List.mem_cons_of_mem _ he))
  simpa only [scaled,lengths,zero_add,List.map_map,Function.comp_def,F] using!
    g (tests (2^k)) fun _ z => z

theorem continued_smooth (m : Margin a x) (h : Regular a.η L U) (n top : ℕ) :
    ContDiff ℝ 2 (continued a U top x n (M := M)) :=
  ((smooth_energy m h M).of_le (m := 2) (by norm_num)).add (active_smooth a n top)

lemma active_nonneg (a : Params) (n top : ℕ) (u : Field M) : 0 ≤ active a n top u := by
  refine sum_nonneg fun i _ => sum_nonneg fun k _ => List.sum_nonneg ?_
  intro y hy
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact Radial.nonneg (Radial.join_mem n).2 v

lemma active_zero (a : Params) (n top : ℕ) : active a n top (0:Field M) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
  have v : listCost a i k (0:Field M) = 0 := (walls_regular a i k).2.self_of_nhds
  unfold listCost at v
  generalize scaled a (periodic (0:Field M) i) 0 k = l at *
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.sum_cons,add_eq_zero] at v
    have e : y ≤ 1/2 := by
      by_contra! hy
      have p : 0 < y-1/2 := by linarith
      have b := v.1
      rw [wall,ite_eq_right hy.not_ge] at b
      split at b
      · rename_i hl
        have := sub_pos.mpr hl
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' b
      exact ENNReal.top_ne_zero b
    rw [List.map_cons,List.sum_cons,ih v.2,add_zero,Radial.cut,
      ite_eq_left (by linarith [(Radial.join_mem n).1]),Radial.flat e]

def regularBase (a : Params) (U : Correction) (top : ℕ) (x : ℝ) (n : ℕ) (u : Field M) :=
  exp (-((ENNReal.ofReal (smoothEnergy a U x u)).toReal + active a n top u))

lemma regular_weight (m : Margin a x) (h : Regular a.η L U) (top n M : ℕ) :
    Weight (regularBase a U top x n (M := M)) := by
  have c : Continuous (regularBase a U top x n (M := M)) := by
    unfold regularBase
    simp only [ENNReal.toReal_ofReal']
    have d := (smooth_energy m h M).continuous
    have e := (active_smooth (M := M) a n top).continuous
    fun_prop
  refine ⟨c.measurable,fun u => ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (neg_nonpos.mpr (add_nonneg ENNReal.toReal_nonneg (active_nonneg a n top u)))⟩,
    c.continuousAt,?_⟩
  simp [regularBase,active_zero,energy_origin m]

lemma regular_limit (a : Params) (U : Correction) (top : ℕ) (x : ℝ) (u : Field M) :
    Tendsto (fun n => regularBase a U top x n u) atTop
      (𝓝 (base (convexEnergy a U top x M) u)) := by
  change Tendsto _ _ (𝓝 (boltz (_ + ∑ i, ∑ k ∈ range (top+1), listCost a i k u)))
  rw [boltz_add]
  simp_rw [boltz_sum]
  simp only [regularBase,active,neg_add,Real.exp_add,← sum_neg_distrib,Real.exp_sum]
  have e : boltz (ENNReal.ofReal (smoothEnergy a U x u)) =
      exp (-(ENNReal.ofReal (smoothEnergy a U x u)).toReal) :=
    ite_eq_right ENNReal.ofReal_ne_top
  rw [e]
  exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ =>
    tendsto_finsetProd _ fun k _ => Radial.list_limit _)

def regularization (m : Margin a x) (h : Regular a.η L U) (top M : ℕ) :
    Approximation (base (convexEnergy a U top x M)) :=
  ⟨regularBase a U top x,fun n => regular_weight m h top n M,
    .of_forall (regular_limit a U top x)⟩

end Orient.Vib.FinVol
