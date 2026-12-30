import Order.GuardVariance

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l L : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {U : Correction}

lemma drift_continuous (mar : Margin a (l/2)) (reg : Regular a.η L U)
    (θ : G.Angles) (k : ℕ) (s : G.Sites) :
    Continuous (G.driftList a U θ k s) := by
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  let Z (w : InputVec b × ℝ) := triPoint l + w.2 • G.chartError θ s
  let Q (w : InputVec b × ℝ) := G.naturalRead s w.1 + w.2 • G.shiftRead θ s w.1
  let F (w : InputVec b × ℝ) :=
    Mod.listDifference a U (offsets (listRadius a*2^k)) k (Z w) (Q w)
  have sm (z : InputVec b) : ContDiffAt ℝ 2 F (z,0) := by
    refine (Mod.difference_smooth (x := (z,(0:ℝ))) (z := Z) (q := Q)
      (V := offsets (listRadius a*2^k)) mar reg (by simp [offsets_iff]) ?_
      (by simp [Z,triPoint_zero,G.chartError_zero]) (by simp [Q,G.natural_zero,G.shift_zero])
      (fun _ => contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)) ?_ k).of_le
      (by norm_num)
    · simp only [Z,zero_smul,add_zero]
      exact tri_apart (half_lt_self hl) _
    intro i
    simp only [Q,Pi.add_apply,Pi.smul_apply,naturalRead,shiftRead,← G.tiltMap_apply]
    exact ((G.sampleMap false s i).contDiff.comp contDiff_fst).contDiffAt.add
      (contDiffAt_snd.smul ((G.tiltMap θ s i).contDiff.comp contDiff_fst).contDiffAt)
  have eq (z : InputVec b) : G.driftList a U θ k s z = fderiv ℝ F (z,0) (0,1) := by
    have path (t : ℝ) : (z,(0:ℝ)) + t • (0,1) = (z,t) := by simp
    change deriv (fun t : ℝ => F (z,t)) 0 = _
    simpa only [path] using (Mod.Line.along (sm z) (0,1)).first.deriv
  rw [funext eq,continuous_iff_continuousAt]
  intro z
  have ev : ContinuousAt (fun w => fderiv ℝ F w (0,1)) (z,0) :=
    ((sm z).fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  exact ev.comp (f := fun x => (x,(0:ℝ))) (continuousAt_id.prodMk continuousAt_const)

theorem drift_integrable (w : Window) :
    ∀ᶠ a in table w, ∀ {b : Record} {p : Period} {y : b.Space} {l L : ℝ} {U : Correction}
      (G : Net b p y l a.analytic), Margin a (l/2) → Regular a.η L U →
      PlaneNorm a.η U a.normBudget → 5 ≤ listRadius a →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ (θ : G.Angles) (N : ℕ) (μ : Measure (InputVec b)), IsProbabilityMeasure μ →
      Integrable (G.motionTotal θ (listRadius a) N) μ →
      Integrable (G.driftTotal a U θ N) μ ∧ Integrable (G.changeTotal a U θ N) μ := by
  filter_upwards [Mod.guard_table w,analytic_range w,tight_range w,guard_work w]
    with a guard small tc work
  intro b p y l L U G mar reg norm hb fixed θ N μ prob motion
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  let C := ∑ k ∈ range N, ∑ _s ∈ G.core (listRadius a) k, (4/63:ℝ)^k
  have bound (x) : |G.driftTotal a U θ N x| ≤ G.motionTotal θ (listRadius a) N x + C := by
    simp only [driftTotal,motionTotal,C,mul_sum,← sum_add_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s hs => ?_))
    let T := listRadius a*2^k
    let M := G.motionSize θ T s x
    have size := G.movement_size θ T s x
    have sep := G.moved_sep hl hb tc fixed small.1 θ hs
    have cost := (guard mar reg norm k (G.naturalRead s x) (G.chartError θ s)
      (G.shiftRead θ s x) (√M) (G.natural_zero ..) (G.chartError_zero ..) (G.shift_zero ..)
      sep (sqrt_nonneg _) size.1 size.2).2.1
    have root : √M ≤ M + 1 := (sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)).trans
      (sqrt_le_self_iff.mpr (.inr (le_add_of_nonneg_left (G.motionSize_nn ..))))
    refine cost.trans ((mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ (4/63:ℝ)^k)).trans_eq ?_)
    rw [mul_add,mul_one]
  have cont : Continuous (G.driftTotal a U θ N) :=
    continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun s _ =>
      G.drift_continuous mar reg θ k s
  have drift : Integrable (G.driftTotal a U θ N) μ :=
    (motion.add (integrable_const C)).mono' cont.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact bound x)
  obtain ⟨sm,err⟩ := work G mar reg norm hb fixed θ N
  refine ⟨drift,(motion.add drift.abs).mono' sm.continuous.aestronglyMeasurable
    (.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (err x).1)

end Orient.Vib.Pinned.Net
