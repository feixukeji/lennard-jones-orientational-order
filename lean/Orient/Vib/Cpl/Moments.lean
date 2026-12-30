import Orient.Vib.Cpl.Law
import Orient.Vib.Cpl.Multiplier

/-! Passing the chart bounds through arbitrary couplings, before imposing
stationarity. All distributional input here concerns one marginal at a time. -/
noncomputable section
open MeasureTheory Orient.Couple Finset
open scoped RealInnerProductSpace
namespace Orient.Vib.Cpl

variable {d e k : ℕ} {U : Law d k} {V : Law e k} {J : Plan d e}
    {C : ℝ} {u : Vec k}

def Budget {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (B : ℝ) :=
  Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B

namespace Budget
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}

lemma mono (h : Budget μ f a) (e : a ≤ b) : Budget μ f b := ⟨h.1,h.2.trans e⟩

lemma add (h : Budget μ f a) (l : Budget μ g b) :
    Budget μ (fun z => f z + g z) (a+b) :=
  ⟨h.1.add l.1,by rw [integral_add h.1 l.1]; exact add_le_add h.2 l.2⟩

lemma mul (h : Budget μ f a) {t : ℝ} (ht : 0 ≤ t) :
    Budget μ (fun z => t*f z) (t*a) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.2 ht⟩

lemma sum {s : Finset ι} {F : ι → Ω → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Budget μ (F i) (A i)) :
    Budget μ (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, A i) :=
  ⟨integrable_finsetSum _ fun i hi => (h i hi).1,by
    rw [integral_finsetSum _ fun i hi => (h i hi).1]
    exact sum_le_sum fun i hi => (h i hi).2⟩

lemma marginals {P : Measure (Vec d)} {Q : Measure (Vec e)} (hj : Coupled P Q J)
    {p : Vec d → ℝ} {q : Vec e → ℝ} (hp : Budget P p a) (hq : Budget Q q b) :
    Budget J (fun z => p z.1 + q z.2) (a+b) := by
  refine add ⟨(fst_mp hj).integrable_comp_of_integrable hp.1,?_⟩
    ⟨(snd_mp hj).integrable_comp_of_integrable hq.1,?_⟩
  · rw [first_marginal hj p hp.1]; exact hp.2
  rw [second_marginal hj q hq.1]; exact hq.2

lemma major (h : Budget μ g a) (hf : Integrable f μ) (le : ∀ z, f z ≤ g z) :
    Budget μ f a := ⟨hf,(integral_mono hf h.1 le).trans h.2⟩

end Budget

lemma square_int (hj : Coupled U.P V.P J) (u : Vec k) :
    Integrable (fun z => W U V u z ^ 2) J :=
  (delta_L2 U.A V.A U.smooth V.smooth U.gibbs V.gibbs hj u).integrable_sq

lemma square_bound (bl : BrascampLieb) (hj : Coupled U.P V.P J) (hc : 0 ≤ C)
    (hu : U.dual C u) (hv : V.dual C u) :
    Budget J (fun z => W U V u z ^ 2) (4*C) := by
  have e := Budget.marginals hj
    ⟨(coord_L2 U.smooth U.gibbs (U.A u)).integrable_sq,Law.second bl hc hu⟩
    ⟨(coord_L2 V.smooth V.gibbs (V.A u)).integrable_sq,Law.second bl hc hv⟩
  refine ((e.mul (by norm_num : (0:ℝ) ≤ 2)).mono (le_of_eq (by ring))).major (square_int hj _) ?_
  intro z
  unfold W delta
  linarith only [sq_nonneg (⟪U.A u,z.1⟫+⟪V.A u,z.2⟫)]

lemma fourth_bound (bl : BrascampLieb) (hj : Coupled U.P V.P J) (hc : 0 ≤ C)
    (hu : U.dual C u) (hv : V.dual C u) :
    Budget J (fun z => W U V u z ^ 4) (16*quartic C) := by
  have h := Budget.marginals hj (p := fun x => ⟪U.A u,x⟫^4) (q := fun y => ⟪V.A u,y⟫^4)
    (a := quartic C) (b := quartic C) (Law.fourth bl hc hu) (Law.fourth bl hc hv)
  have t := (h.mul (by norm_num : (0:ℝ) ≤ 8)).mono
    (show 8 * (quartic C+quartic C) ≤ 16*quartic C by linarith)
  have w (z : Sample d e) :
      W U V u z ^ 4 ≤ 8*(⟪U.A u,z.1⟫^4+⟪V.A u,z.2⟫^4) := by
    let x := ⟪U.A u,z.1⟫
    let y := ⟪V.A u,z.2⟫
    change (x-y)^4 ≤ 8*(x^4+y^4)
    have a : (x-y)^2 ≤ 2*(x^2+y^2) := by linarith [sq_nonneg (x+y)]
    linarith only [pow_le_pow_left₀ (sq_nonneg _) a 2,sq_nonneg (x^2-y^2)]
  refine t.major ?_ w
  exact t.1.mono_nonneg (by unfold W delta; fun_prop)
    (.of_forall fun _ => by positivity) (.of_forall w)

lemma fourths_budget (bl : BrascampLieb) (hj : Coupled U.P V.P J) (hc : 0 ≤ C)
    {n N : ℕ} (a : ℕ → Fin n → Vec k)
    (ha : ∀ l ∈ range N, ∀ i, U.dual C (a l i) ∧ V.dual C (a l i)) :
    Budget J (fun z => fourths N (fun l i => W U V (a l i) z)) (80*n*quartic C) := by
  have e (l) (hl : l ∈ range N) :
      Budget J (fun z => (4/5:ℝ)^l*∑ i, W U V (a l i) z ^ 4)
        ((4/5:ℝ)^l * (n*(16*quartic C))) := by
    apply Budget.mul _ (by positivity)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Budget.sum (s := univ) (fun i _ => fourth_bound bl hj hc (ha l hl i).1 (ha l hl i).2)
  refine (Budget.sum e).mono ?_
  rw [← sum_mul]
  have p : 0 ≤ quartic C := by unfold quartic; positivity
  exact (mul_le_mul_of_nonneg_right (geometric (q := 4/5) (by norm_num) le_rfl N)
    (by positivity : 0 ≤ n*(16*quartic C))).trans_eq (by ring)

end Orient.Vib.Cpl
