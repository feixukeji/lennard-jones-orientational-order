import Order.GuardForce
import Order.GuardScores

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

lemma derivative_double {ι κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (J : ι → Finset κ) (f : ι → κ → E → ℝ) (x v : E)
    (sm : ∀ i ∈ I, ∀ j ∈ J i, DifferentiableAt ℝ (f i j) x) :
    fderiv ℝ (fun z => ∑ i ∈ I, ∑ j ∈ J i, f i j z) x v =
      ∑ i ∈ I, ∑ j ∈ J i, fderiv ℝ (f i j) x v := by
  rw [fderiv_fun_sum (fun i hi => DifferentiableAt.fun_sum (sm i hi)),_root_.sum_apply]
  exact sum_congr rfl fun i hi => by rw [fderiv_fun_sum (sm i hi),_root_.sum_apply]

variable {b : Record} {p : Period} {y : b.Space} {l B : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

lemma read_total (hl : 0 < l) (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (hb : 5 ≤ B) (n : ℕ) (phys : Bool) (u : b.Space) :
    G.readTotal phys B n u ≤
      384*(∑ k ∈ range n, (4/63:ℝ)^k * (listLog (B*2^k))^1 * (1+8*(B*2^k))^3) *
        G.gradient phys u := by
  have bp : 0 < B := by linarith only [hb]
  rw [readTotal,mul_sum,sum_mul]
  refine sum_le_sum fun k _ => ?_
  let T := B*2^k
  have tp : 0 ≤ T := by unfold T; positivity
  choose v mem eq using fun s : G.Sites =>
    exists_mem_eq_sup' (insert_nonempty (0:Lattice) (offsets T))
      (fun i => ‖G.diff phys u s i‖)
  have total := G.lists_log phys u (G.core B k) tp
    (fun _ h => (G.core_room hl hq tc fixed pin hb h).1) v (fun s _ => mem s)
  have equal (s) : patchMax T (G.diff phys u s) = ‖G.diff phys u s (v s)‖ := eq s
  simp_rw [show B*2^k = T from rfl,equal,pow_one]
  have larger := pow_le_pow_right₀ (by linarith only [tp] : 1 ≤ 1+8*T)
    (by decide : 2 ≤ (3:ℕ))
  have more := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left larger
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 384) (zero_le_one.trans (listLog_ge tp))))
    (G.gradient_nn phys u)
  exact (mul_le_mul_of_nonneg_left (total.trans more)
    (by positivity : 0 ≤ (4/63:ℝ)^k)).trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem guard_work (w : Window) :
    ∀ᶠ a in table w, ∀ {b : Record} {p : Period} {y : b.Space} {l L : ℝ} {U : Correction}
      (G : Net b p y l a.analytic), Margin a (l/2) → Regular a.η L U →
      PlaneNorm a.η U a.normBudget → 5 ≤ listRadius a →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ (θ : G.Angles) (n : ℕ), ContDiff ℝ 2 (G.changeTotal a U θ n) ∧
      ∀ x, |G.changeTotal a U θ n x - G.driftTotal a U θ n x| ≤
        G.motionTotal θ (listRadius a) n x ∧ ∀ v,
      (fderiv ℝ (G.changeTotal a U θ n) x v - G.totalScore a U θ n x v)^2 ≤
        G.motionTotal θ (listRadius a) n x *
          G.readTotal true (listRadius a) n (axesBack (G.toFrames θ) v) := by
  filter_upwards [Mod.guard_table w,analytic_range w,tight_range w] with a guard small tc
  intro b p y l L U G mar reg norm hb fixed θ n
  have hl : 0 < l := by linarith only [mar.gap,mar.eta]
  have apart := fun k s (h : s ∈ G.core (listRadius a) k) =>
    G.moved_sep hl hb tc fixed small.1 θ h
  have sm := fun k s h => G.change_smooth mar reg θ (apart k s h)
  refine ⟨ContDiff.sum fun k _ => ContDiff.sum fun s hs => sm k s hs,fun x => ?_⟩
  let T (k : ℕ) := listRadius a*2^k
  let M (k : ℕ) (s : G.Sites) := G.motionSize θ (T k) s x
  have cost (k) (s) (hs : s ∈ G.core (listRadius a) k) :=
    guard mar reg norm k (G.naturalRead s x) (G.chartError θ s) (G.shiftRead θ s x) (√(M k s))
      (G.natural_zero ..) (G.chartError_zero ..) (G.shift_zero ..) (apart k s hs)
      (sqrt_nonneg _) (G.movement_size θ (T k) s x).1 (G.movement_size θ (T k) s x).2
  constructor
  · rw [changeTotal,driftTotal,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
    rw [← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s hs => ?_)
    have e := (cost k s hs).1
    rwa [sq_sqrt (show 0 ≤ M k s from G.motionSize_nn ..)] at e
  intro v
  let d := axesBack (G.toFrames θ) v
  let R k s := patchMax (T k) (G.diff true d s)
  unfold changeTotal totalScore
  rw [derivative_double _ _ (G.changeList a U θ) _ _
    (fun k _ s h => (sm k s h).differentiable (by norm_num) x)]
  simp only [_root_.sum_apply,← sum_sub_distrib]
  refine joint_sum_sq _ _ _ M R (fun k => (4/63:ℝ)^k)
    (fun _ _ => by positivity) (fun _ _ _ _ => G.motionSize_nn ..) ?_
  intro k _ s hs
  rw [G.change_force mar reg θ (apart k s hs)]
  apply (cost k s hs).2.2 0 (G.movedRead θ s v) (R k s) rfl (G.moved_zero ..)
    (patchMax_nn ..)
  · intro i _
    rw [Pi.zero_apply,norm_zero]
    exact patchMax_nn ..
  intro i hi
  rw [G.moved_read,Function.comp_apply,LinearIsometryEquiv.norm_map]
  exact patchMax_le _ _ i hi

end Orient.Vib.Pinned.Net
