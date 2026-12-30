import Order.RayBound
import Order.PowerCoeff
import Order.PairOrigin

noncomputable section
open LJ Real Set Filter Topology
namespace Orient.Vib.Mod
open Concrete FinVol

theorem piece_hessian (w : Window) {g : ℝ → ℝ} (sm : ContDiffOn ℝ 2 g (Ioi 0))
    {C : ℝ} (hc : 0 < C) (s : ℝ) :
    ∃ K > 0, ∀ {M : ℕ} {F : Field M → ℝ}, ContDiff ℝ 2 F →
      F 0 = 0 → fderiv ℝ F 0 = 0 → (∀ u v, |D₂ F u v v| ≤ C*edges v) →
      ∀ x ∈ interval w, ∀ (h : ℝ) (u v : Field M),
        |D₂ (piecePower g s F) (x,u) (h,v) (h,v)| ≤ K*(h^2*edges u+edges v) := by
  obtain ⟨B,hb,p⟩ := power_coefficient w g sm
  obtain ⟨A,ha,r⟩ := ray_bound hb hc s
  have bp := zero_lt_one.trans_le hb
  refine ⟨4*B*A,by positivity,?_⟩
  intro M F reg z d b x hx h u v
  obtain ⟨xp,xb,gx,q⟩ := p x hx
  obtain ⟨l,m,hg,gl,gm⟩ := q h
  obtain ⟨i,j,hf,f₀,fi,fj⟩ := r reg z d b x h u v xp xb
  have line := Line.along (piecePower_regular (s := s) sm reg (x,u) xp) (h,v)
  have eq := line.second.unique (hg.mul hf).second
  rw [eq,zero_mul,add_zero]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have a := mul_le_mul gm f₀ (abs_nonneg _) (by positivity)
  have e := mul_le_mul_of_nonneg_right gl (abs_nonneg i)
  have f := mul_le_mul_of_nonneg_left fi bp.le
  have k := mul_le_mul gx fj (abs_nonneg _) bp.le
  simp only [zero_mul,add_zero] at a
  linarith only [a,e,f,k,show 0 ≤ B*A*edges v by have := edges_nn v; positivity]

def jointPairs (a : Params) (M : ℕ) (z : ℝ × Field M) := pairs a z.1 (M/4:ℝ) z.2

theorem pair_joint_bound (w : Window) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ M ≥ 4, ∀ x ∈ interval a.w, ∀ u : Field M,
      ContDiffAt ℝ 2 (jointPairs a M) (x,u) ∧ ∀ h v,
        |D₂ (jointPairs a M) (x,u) (h,v) (h,v)| ≤ K*(h^2*edges u+edges v) := by
  obtain ⟨x,hx,y,hy,g,l,pg,pl,eq⟩ := joint_pair w
  obtain ⟨c,C,hc,hC,forms⟩ := periodic_pairs w
  obtain ⟨G,hG,bg⟩ := piece_hessian w pg hC x
  obtain ⟨L,hL,bl⟩ := piece_hessian w pl hC y
  refine ⟨G+L,by positivity,?_⟩
  have hw : ∀ᶠ a in table w, a.w = w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [hw,forms,domains w] with a ha p dom
  intro M hm z hz u
  let R := (M/4:ℝ)
  have hr : 1 ≤ R := by unfold R; linarith [show (4:ℝ) ≤ M by exact_mod_cast hm]
  have mx := dom.margin x (ha.symm ▸ hx)
  have my := dom.margin y (ha.symm ▸ hy)
  have sm (t) (ht : t ∈ interval w) (u v : Field M) :
      |D₂ (pairs a t R) u v v| ≤ C*edges v := by
    obtain ⟨lo,hi⟩ := p t (ha.symm ▸ ht) M (by omega) _ hr u v
    rwa [abs_of_nonneg ((mul_nonneg hc.le (edges_nn _)).trans lo)]
  have zx : 0 < z := by
    have m := dom.margin z hz
    linarith [m.eta,m.gap]
  let P := piecePower g x (pairs a x R (M := M))
  let Q := piecePower l y (pairs a y R (M := M))
  have f : jointPairs a M =ᶠ[𝓝 (z,u)] fun t => P t + Q t :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds zx)).mono fun t ht => eq a ha M R t ht
  have sp : ContDiffAt ℝ 2 P (z,u) := piecePower_regular pg (pairs_smooth mx R) _ zx
  have sq : ContDiffAt ℝ 2 Q (z,u) := piecePower_regular pl (pairs_smooth my R) _ zx
  have s := (sp.add sq).congr_of_eventuallyEq f
  refine ⟨s,?_⟩
  intro h v
  have d := ((Line.along sp (h,v)).add (Line.along sq (h,v))).congr
    (g := fun t : ℝ => jointPairs a M ((z,u)+t • (h,v))) (by
      have e := (Line.affine (z,u) (h,v) 0).continuousAt
      rw [ContinuousAt,zero_smul,add_zero] at e
      exact e.eventually f)
  rw [(Line.along s (h,v)).second.unique d.second,add_mul]
  have zw : z ∈ interval w := ha ▸ hz
  obtain ⟨ox,dx⟩ := pair_origin mx M R
  obtain ⟨oy,dy⟩ := pair_origin my M R
  exact (abs_add_le _ _).trans (add_le_add
    (bg (pairs_smooth mx _) ox dx (sm x hx) z zw h u v)
    (bl (pairs_smooth my _) oy dy (sm y hy) z zw h u v))

end Orient.Vib.Mod
