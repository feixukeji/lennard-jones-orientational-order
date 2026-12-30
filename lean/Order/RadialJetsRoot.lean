import Order.RadialJetsBounds
import Order.WallJets

noncomputable section
open LJ Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet.Radial
open Concrete

private lemma wall_comp (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ X g, polynomialArg X R d g → TwoCuts X R D (wallWeight ∘ g) := by
  obtain ⟨⟨s,r,_,_,one,b⟩,⟨t,u,_,_,one',c⟩⟩ := wall_jets
  obtain ⟨m,g⟩ := compose_jets s r one b d
  obtain ⟨n,h⟩ := compose_jets t u one' c d
  refine ⟨max m n,?_⟩
  filter_upwards [g,h,eventually_ge_atTop (1:ℝ)] with R w v hr
  exact fun X f hf => ⟨(w X f hf).raise hr (le_max_left _ _),
    (v X f hf).raise hr (le_max_right _ _)⟩

private lemma small_root {R : ℝ} {d : ℕ} {g : Fun} (hr : 4 ≤ R)
    (c : ContinuousAt g id) (small : g id < (R^(d+d+2))⁻¹) :
    ∀ᶠ u in 𝓝 (id : Map), √(g u) < 1/2 ∧ √(g u) < (R^d)⁻¹ := by
  have r : 1 ≤ R := by linarith
  have bound : 4 ≤ R^(d+d+2) := hr.trans (le_self_pow₀ r (by omega))
  filter_upwards [c.eventually (gt_mem_nhds small)] with u hu
  refine ⟨(Real.sqrt_lt' (by norm_num)).mpr (lt_of_lt_of_le hu ?_),
    (Real.sqrt_lt' (by positivity)).mpr (lt_of_lt_of_le hu ?_)⟩
  · exact (inv_anti₀ (by norm_num) bound).trans_eq (by norm_num)
  rw [inv_pow,pow_two,← pow_add]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ r (by omega))

-- Only differentiate the square root when it stays above a polynomial
-- threshold. Below it all three outer functions are constant locally.
lemma root_cuts (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (X : Cloud) (g : Fun), polynomialArg X R (d+d+2) g →
      TwoCuts X R D (fun u => wallWeight (√(g u))) ∧
      ∀ lo hi, (R^d)⁻¹ ≤ lo → (R^d)⁻¹ ≤ hi-lo → hi ≤ R^d →
        TwoCuts X R D (fun u => fall lo hi (√(g u))) ∧
        TwoCuts X R D (fun u => rise lo hi (√(g u))) := by
  obtain ⟨e,root⟩ := root_jets (d+d+2)
  obtain ⟨m,wall⟩ := wall_comp e
  obtain ⟨n,step⟩ := step_jets (d+max d e+1)
  refine ⟨max m n,?_⟩
  filter_upwards [root,wall,step,eventually_ge_atTop (4:ℝ)] with R rt w st hr
  intro X g hg
  have r : 1 ≤ R := by linarith
  rcases le_or_gt (R^(d+d+2))⁻¹ (g id) with large|small
  · have h := rt X g hg large
    refine ⟨(w X _ h).raise r (le_max_left _ _),fun lo hi hl gap hu => ?_⟩
    obtain ⟨a,b⟩ := shift_args (by linarith) h hl gap hu
    exact ⟨(st X _ a).raise r (le_max_right _ _),(st X _ b).raise r (le_max_right _ _)⟩
  have near := small_root hr hg.1 small
  have one := fixed_cuts X r (max m n) (y := 1) ⟨zero_le_one,le_rfl⟩
  have zero := fixed_cuts X r (max m n) (y := 0) ⟨le_rfl,zero_le_one⟩
  refine ⟨one.congr (near.mono fun _ h => (WallJets.left_value h.1.le).symm),
    fun lo hi hl gap _ => ?_⟩
  have p : 0 < hi-lo := lt_of_lt_of_le (by positivity) gap
  constructor
  · refine one.congr ?_
    filter_upwards [near] with u h
    exact (step_one ((one_le_div p).mpr (sub_le_sub_left (h.2.le.trans hl) hi))).symm
  refine zero.congr ?_
  filter_upwards [near] with u h
  exact (step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.2.le.trans hl)) p.le)).symm

lemma square_arg {X : Cloud} {R : ℝ} {d : ℕ} {g : Fun}
    (hr : 256 ≤ R) (h : polynomialArg X R d g) :
    polynomialArg X R (d+d+2) (fun u => g u^2) := by
  have r : 1 ≤ R := by linarith
  refine (Fits.square (show Fits X (R^d) g from h)).mono ?_
  rw [pow_add,pow_add,mul_comm (2^8:ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((by norm_num : (2:ℝ)^8 ≤ 256).trans (hr.trans (le_self_pow₀ r (by decide)))) (by positivity)

end Orient.Swap.Jet.Radial
