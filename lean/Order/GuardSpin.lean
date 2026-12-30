import Order.ScoreExact
import Order.SpinPieces

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q T B : ℝ} (G : Net b p y l q)

lemma patchMax_eq (T : ℝ) (P : Patch) :
    ∃ i ∈ insert 0 (offsets T), patchMax T P = ‖P i‖ :=
  exists_mem_eq_sup' (insert_nonempty _ _) (fun i => ‖P i‖)

lemma patchMax_sum (hl : 0 < l) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (hb : 5 ≤ B) {k : ℕ} {D : Finset G.Sites} (sub : D ⊆ G.core B k)
    (v : InputVec b) :
    let T := B*2^k
    (∑ s ∈ D, patchMax T (G.naturalRead s v)^2) ≤
      384*listLog T*(1+8*T)^2*G.gradient false ((flatten b).symm v) := by
  intro T
  choose w mem eq using fun s => patchMax_eq T (G.naturalRead s v)
  simp_rw [eq,G.natural_read]
  have bp : 0 < B := by linarith only [hb]
  exact G.lists_log false _ _ (by positivity) (fun s h =>
    (G.core_room hl hq tc fixed pin hb (sub h)).1) w (fun s _ => mem s)

lemma shift_max (θ : G.Angles) (u : InputVec b) (small : ∀ i, ‖(flatten b).symm u i‖ ≤ 2)
    {ρ : ℝ} (hr : 0 < ρ) {s : G.Sites} (deep : ρ ≤ G.distance s) (T : ℝ) :
    patchMax T (G.shiftRead θ s u)^2 ≤ 16*G.patchBill θ s (listWidth T)/ρ^2 := by
  obtain ⟨v,hv,eq⟩ := patchMax_eq T (G.shiftRead θ s u)
  rw [eq]
  exact G.shift_small θ u small deep hr (list_distance hv)

set_option maxHeartbeats 1200000 in
theorem list_spin_test (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {L C t : ℝ} {U : Correction} (G : Net b p y l a.analytic),
      Regular a.η L U → PlaneNorm a.η U a.normBudget →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (k : ℕ), ∀ D ⊆ G.core (listRadius a) k,
      ∀ ρ : ℝ, 0 < ρ → (∀ s ∈ D, ρ ≤ G.distance s) →
      ∀ u : InputVec b, (∀ i, ‖(flatten b).symm u i‖ ≤ 2) →
      let T := listRadius a*2^k
      let μ := probability (P.energy t)
      let f := fun z => ∑ s ∈ D, G.listScore a U θ k s z u
      MemLp f 2 μ ∧ varianceCost μ f ≤ (K*(4/63:ℝ)^k * listLog T * (1+8*T))^2 *
        (∑ s ∈ D, G.patchBill θ s (listWidth T))/ρ^2 := by
  refine ⟨√(6144/c),by positivity,?_⟩
  filter_upwards [score_exact w,half_margin w,Block.trace_table w 0 0,analytic_range w,tight_range w]
    with a est half rad small tc
  intro l mem b p y L C t U G reg norm fixed pin F n m I bound hC P ht θ k D sub ρ hr deep u hu T μ f
  have mar := half.2.2 l mem
  have hl : 0 < l := by linarith only [mar.gap,mar.eta]
  have hb : 5 ≤ listRadius a := rad.2.2.1.symm ▸ radius_five w
  have bp : 0 < listRadius a := by linarith
  have lp := listLog_ge (by unfold T; positivity : 0 ≤ T)
  have info := est G mar reg norm θ k
  let W := (4/63:ℝ)^k
  let h s := patchMax T (G.shiftRead θ s u)
  let Y := ∑ s ∈ D, G.patchBill θ s (listWidth T)
  have yn : 0 ≤ Y := sum_nonneg fun _ _ => G.patchBill_nn ..
  have wp : 0 < W := by unfold W; positivity
  have sm (s) := G.listScore_smooth mar reg θ k s u
  have smooth : ContDiff ℝ 1 f := ContDiff.sum fun s _ => sm s
  have := (probability_gibbs (P.regular ht)).1
  have sq : MemLp f 2 μ := by
    refine MemLp.of_bound smooth.continuous.aestronglyMeasurable (∑ s ∈ D, W*h s)
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => (info s z u 0).1)
  have total : (∑ s ∈ D, h s ^ 2) ≤ 16*Y/ρ^2 := by
    unfold Y
    rw [mul_sum,sum_div]
    exact sum_le_sum fun s hs => G.shift_max θ u hu hr (deep s hs) T
  let price := W^2*(16*Y/ρ^2)*(384*listLog T*(1+8*T)^2)
  have nn := zero_le_one.trans lp
  have pp : 0 ≤ price := by unfold price; positivity
  refine ⟨sq,le_trans (gradient_variance bound hc hC P ht smooth sq pp ?_) ?_⟩
  · intro x v
    let g s := patchMax T (G.naturalRead s v)
    have eval : |fderiv ℝ f x v| ≤ W*∑ s ∈ D, h s*g s := by
      unfold f
      rw [fderiv_fun_sum (fun s _ => (sm s).differentiable_one x),_root_.sum_apply,mul_sum]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ =>
        (info s x u v).2.trans_eq (mul_assoc ..))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) eval 2).trans ?_
    rw [mul_pow]
    have rhs := G.patchMax_sum hl small.1 tc fixed pin hb sub v
    exact (mul_le_mul_of_nonneg_left ((sum_mul_sq_le_sq_mul_sq D h g).trans
      (mul_le_mul total rhs (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
      (sq_nonneg W)).trans_eq (by unfold price T; ring)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
  have step := le_self_pow₀ lp (by decide : (2:ℕ) ≠ 0)
  unfold price
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step (by norm_num : (0:ℝ) ≤ 384))
      (sq_nonneg (1+8*T))) (by positivity : 0 ≤ W^2*(16*Y/ρ^2))) hc.le).trans_eq
      (by unfold Y W; ring)

end Orient.Vib.Pinned.Net
