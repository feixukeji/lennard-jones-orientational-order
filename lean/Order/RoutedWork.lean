import Order.PairTotal

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma routedCost_nn (θ : G.Angles) (R : ℝ) (V : Finset Lattice) (z : InputVec b) :
    0 ≤ G.routedCost θ R V z := G.weigh_nn R V (fun _ _ => G.pairSize_nn ..)

lemma routedTilt_nn (θ : G.Angles) (R : ℝ) (V : Finset Lattice) (z : InputVec b) :
    0 ≤ G.routedTilt θ R V z := G.weigh_nn R V (fun _ _ => sq_nonneg _)

theorem routed_work (w : Window) (R : ℝ) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      (G : Net b p y l a.analytic), Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ (θ : G.Angles) (V : Finset Lattice), 0 ∉ V →
      ContDiff ℝ 2 (G.routedChange a θ R V) ∧ ∀ z,
      |G.routedChange a θ R V z - G.routedDrift a θ R V z| ≤ K*G.routedCost θ R V z ∧
      ∀ u, (fderiv ℝ (G.routedChange a θ R V) z u - G.routedScore θ R V z u)^2 ≤
        G.routedCost θ R V z *
          (4*K^2*fourthSum V * G.gradient true (axesBack (G.toFrames θ) u)) := by
  obtain ⟨K,hk,est⟩ := pair_table w R
  refine ⟨K,hk,?_⟩
  filter_upwards [est] with a bound
  intro l mem b p y G ok card fixed θ V nz
  have term (v) (hv : v ∈ V) := bound l mem G ok card fixed θ (ne_of_mem_of_not_mem hv nz)
  refine ⟨ContDiff.sum fun v hv => ContDiff.sum fun s hs => (term v hv s hs).1,fun z => ?_⟩
  constructor
  · rw [routedChange,routedDrift,routedCost,weigh,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
    rw [← sum_sub_distrib,← mul_assoc,← div_eq_mul_inv,mul_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s hs => ((term v hv s hs).2 z).1)
  intro u
  unfold routedChange routedScore
  rw [derivative_double _ _ (fun v s => G.pairChange a θ s v) z u
    (fun v hv s hs => (term v hv s hs).1.differentiable (by norm_num) z)]
  simp only [_root_.sum_apply,← sum_sub_distrib]
  exact G.weigh_dual nz R true _ hk _ (fun v s => G.pairSize θ s v z)
    (fun _ _ => G.pairSize_nn ..) (fun v hv s hs => ((term v hv s hs).2 z).2 u)

lemma routed_gradient {a : Params} (G : Net b p y l a.analytic)
    {c t K B : ℝ} (hc : 0 < c) (ht : 0 < t) (hk : 0 < K)
    (θ : G.Angles) {R : ℝ} {V : Finset Lattice}
    (le : fourthSum V ≤ B) (sm : ContDiff ℝ 2 (G.routedChange a θ R V))
    (z v : InputVec b)
    (err : (fderiv ℝ (G.routedChange a θ R V) z v - G.routedScore (a := a) θ R V z v)^2 ≤
        G.routedCost θ R V z *
          (4*K^2*fourthSum V * G.gradient true (axesBack (G.toFrames θ) v))) :
    fderiv ℝ (fun x => -(G.routedChange a θ R V x)/12) z v ≤
      -(G.routedScore (a := a) θ R V z v)/12 + G.physicalCost (G.toFrames θ) c t v/8 +
      2*(4*K^2*B*(2/c))*G.routedCost θ R V z := by
  let M := 4*K^2*B*(2/c)
  let F := G.routedChange a θ R V
  let p := G.physicalCost (G.toFrames θ) c t v
  let g := G.routedScore (a := a) θ R V z v
  let q := G.routedCost θ R V z
  have f : 0 ≤ fourthSum V := fourthSum_nn _
  have bp := f.trans le
  have mn : 0 ≤ M := by unfold M; positivity
  have qn : 0 ≤ q := G.routedCost_nn ..
  have pp : 0 ≤ p := G.cost_positive _ hc ht _
  have prod := mul_le_mul (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 4*K^2))
    (G.cost_gradient (G.toFrames θ) hc ht v) (G.gradient_nn _ _) (by positivity)
  have e : (fderiv ℝ F z v-g)^2 ≤ M*q*p :=
    err.trans ((mul_le_mul_of_nonneg_left prod qn).trans_eq (by unfold M q p; ring))
  have young := work_young (x := (g-fderiv ℝ F z v)/12) pp (mul_nonneg mn qn)
    (by linarith only [e,mul_nonneg (mul_nonneg mn qn) pp])
  have path : (fun x => -(G.routedChange a θ R V x)/12) = fun x => (-1/12:ℝ)*F x :=
    funext fun x => by unfold F; ring
  rw [path,fderiv_const_mul (show DifferentiableAt ℝ F z from sm.differentiable (by norm_num) z),
    smul_apply,smul_eq_mul]
  change -1/12*fderiv ℝ F z v ≤ -g/12+p/8+2*M*q
  linarith only [young]

end Orient.Vib.Pinned.Net
