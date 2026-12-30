import Orient.Swap.Jet.Raw
import Orient.Swap.Step
import Orient.Rec.Period

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Swap.Jet.CrossDecay

-- At least one of the two terms in the step denominator has argument ≥ 1/2.
private lemma step_four {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s d : ℝ, d ≤ η+|s| → step01 ((d-η)/η) ≤ K*s^4 := by
  let b := expNegInvGlue (1/2)
  have bp : 0 < b := expNegInvGlue.pos_of_pos (by norm_num)
  let F := ((4:ℕ).factorial:ℝ)
  have fp : 0 < F := by unfold F; positivity
  refine ⟨F/η^4/b,by positivity,fun s d hd => ?_⟩
  let t := (d-η)/η
  have le : t ≤ |s|/η :=
    div_le_div_of_nonneg_right (by linarith only [hd]) hη.le
  rcases le_or_gt t 0 with h|h
  · rw [step_zero h]
    positivity
  have den : b ≤ stepFn t + stepFn (1-t) := by
    rw [step_glue]
    rcases le_total (1/2:ℝ) t with h|h
    · exact (expNegInvGlue.monotone h).trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
    exact (expNegInvGlue.monotone (show 1/2 ≤ 1-t by linarith)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
  have top : stepFn t ≤ F*t^4 := by
    rw [stepFn,ite_eq_left h,neg_div,one_div,exp_neg]
    have e : t⁻¹^4/F ≤ exp t⁻¹ := pow_div_factorial_le_exp _ (by positivity) 4
    refine (inv_anti₀ (by positivity) e).trans_eq ?_
    rw [inv_div,inv_pow,div_eq_mul_inv,inv_inv]
  change stepFn t / (stepFn t + stepFn (1-t)) ≤ _
  have bound := top.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le le 4) fp.le)
  refine (div_le_div_of_nonneg_right bound (bp.le.trans den)).trans
    ((div_le_div_of_nonneg_left (by positivity) bp den).trans_eq ?_)
  rw [div_pow,show |s|^4 = s^4 by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,pow_mul]]
  ring

private lemma line_step (p : Period) (u : Map) (o : Dir) (s : ℝ) (y : Plane) :
    sepDist p (p.wrap (u y)) (p.wrap (line u o s y)) ≤ |s| := by
  rw [p.sep_wrap]
  refine (p.sep_le_norm _ _).trans ?_
  by_cases h : y = o.1
  · subst y
    simp [line,norm_smul]
  simp [line,Function.update_of_ne h]

private lemma close_pair {η : ℝ} {p : Period} {B A : Cloud} (hη : 0 < η)
    (hb : separated p η B) (ha : separated p η A)
    (bad : ¬(separated p η (B ∪ A) ∧ Disjoint B A)) :
    ∃ x ∈ A, ∃ y ∈ B, sepDist p x.1 y.1 ≤ η := by
  by_contra! far
  apply bad
  constructor
  · intro x hx y hy ne
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hb _ hx _ hy ne
    · rw [p.sep_symm]
      exact far _ hy _ hx
    · exact far _ hx _ hy
    exact ha _ hx _ hy ne
  refine Finset.disjoint_left.mpr fun {x} hx h => ?_
  have e := far x h x hx
  rw [p.sep_self] at e
  exact hη.not_ge e.le

private lemma prod_le {ι : Type} {S : Finset ι} {w : ι → ℝ}
    (h : ∀ i ∈ S, w i ∈ Icc (0:ℝ) 1) {i} (hi : i ∈ S) :
    ∏ j ∈ S, w j ≤ w i := by
  rw [← Finset.mul_prod_erase S w hi]
  exact mul_le_of_le_one_right (h i hi).1
    (prod_range fun _ hj => h _ (Finset.mem_of_mem_erase hj)).2

private lemma one_pair (r : Run) {p : Period} {B A : Cloud}
    {x y : Plane × Bits} (hx : x ∈ A) (hy : y ∈ B) :
    r.crossFactor p B A ≤ step01 ((sepDist p x.1 y.1-r.a.η)/r.a.η) := by
  let w := fun a b : Plane × Bits => step01 ((sepDist p a.1 b.1-r.a.η)/r.a.η)
  have row (a : Plane × Bits) : ∏ b ∈ B, w a b ∈ Icc (0:ℝ) 1 :=
    prod_range fun _ _ => step_range _
  refine (mul_le_of_le_one_left (prod_range (s := A) (fun a _ => row a)).1
    (hard_range r.a.η p A).2).trans ?_
  exact (prod_le (fun a _ => row a) hx).trans (prod_le (w := w x) (fun _ _ => step_range _) hy)

lemma cross_bound {r : Run} {p : Period} {u : Map} {C A : Cloud} (hη : 0 < r.a.η)
    (sep : separated p r.a.η (Run.move p u C))
    (bad : ¬ (separated p r.a.η (Run.move p u C ∪ A) ∧ Disjoint (Run.move p u C) A))
    (o : Dir) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, r.crossFactor p (Run.move p (line u o s) C) A ≤ K*s^4 := by
  by_cases ha : separated p r.a.η A
  · obtain ⟨x,hx,y,hy,near⟩ := close_pair hη sep ha bad
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨K,hK,step⟩ := step_four hη
    refine ⟨K,hK,fun s => ?_⟩
    have mem : (p.wrap (line u o s b.1),b.2) ∈ Run.move p (line u o s) C :=
      Finset.mem_image_of_mem _ hb
    exact (one_pair r hx mem).trans (step s _ ((p.sep_triangle _ (p.wrap (u b.1)) _).trans
      (add_le_add near (line_step p u o s b.1))))
  exact ⟨0,le_rfl,fun _ => by rw [Run.crossFactor,hard_zero hη ha,zero_mul,zero_mul]⟩

end Orient.Swap.Jet.CrossDecay
