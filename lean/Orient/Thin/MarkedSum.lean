import Orient.Thin.Repeated

/-! Count the choices of parents and leaf attachments. The factorial
in the Poisson series leaves only exponential growth. -/
noncomputable section
open MeasureTheory Finset LJ
open scoped Classical ENNReal
namespace Orient.Thin.Cluster
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {p : Period} {k r : ℕ}

def leafCost (r : ℕ) : ℝ := 64^r * cost * (r+1)

lemma leafCost_pos (r : ℕ) : 0 < leafCost r := by
  have := cost_pos
  unfold leafCost
  positivity

lemma pruneCost_eq (r : ℕ) : pruneCost r = ENNReal.ofReal (leafCost r) := by
  have := cost_pos
  rw [pruneCost,starCost,leafCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul
    (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 64),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]

theorem marked_integral (hp : 4 < p.L) (hr : 0 < r) (x : Args k)
    (o : Fin r → Op k) (a : ι) :
    let n := Fintype.card ι
    (∫⁻ y, ENNReal.ofReal (marked p x (List.ofFn o) a y) ∂productLaw p ι) ≤
      ENNReal.ofReal ((n:ℝ)^n * ((n:ℝ)^r * (leafCost r ^ n * tree (some p) x o))) := by
  intro n
  obtain ⟨T,hc,hi⟩ := representatives o
  let S := forests {a} (univ.erase a)
  let F := fun (f : ι → ι) (g : Fin r → ι) =>
    branches p f (univ.erase a) (fun i => x (o i).1) g T
  have hF (f g) : Measurable (F f g) := branches_meas _ _ _ _ _ _
  have hs : S.card ≤ n^n := by
    simpa [Fintype.card_fun,n] using card_le_univ S
  have h1 : ∀ y, ENNReal.ofReal (marked p x (List.ofFn o) a y) ≤
      ∑ f ∈ S, ∑ g, F f g y := reach_expand hc hi p x a
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_finsetSum S (f := fun f y => ∑ g, F f g y)
    (fun f _ => measurable_fun_sum _ fun g _ => hF f g)]
  have he (f : ι → ι) (hf : f ∈ S) :
      (∫⁻ y, ∑ g, F f g y ∂productLaw p ι) ≤
        (n:ℝ≥0∞)^r * (pruneCost r ^ n * ENNReal.ofReal (tree (some p) x o)) := by
    rw [lintegral_finsetSum _ (f := F f) (fun g _ => hF f g)]
    refine (sum_le_card_nsmul _ _ _ (fun g _ => pruned_repeats hp hr x hc
      (mem_forests.mp hf).exits g)).trans ?_
    rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  have hcost := leafCost_pos r
  rw [nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (Nat.cast_nonneg n),
    ENNReal.ofReal_pow (Nat.cast_nonneg n),ENNReal.ofReal_pow hcost.le,
    ENNReal.ofReal_natCast,pruneCost_eq]
  exact mul_le_mul_left (by exact_mod_cast hs) _

lemma marked_norm (hp : 4 < p.L) (hr : 0 < r) (x : Args k)
    (o : Fin r → Op k) (a : ι) {F : (ι → Plane) → ℝ} (hF : Measurable F)
    {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᵐ y ∂productLaw p ι, |F y| ≤ c * marked p x (List.ofFn o) a y) :
    let n := Fintype.card ι
    |∫ y, F y ∂productLaw p ι| ≤ c * ((n:ℝ)^n * ((n:ℝ)^r * (leafCost r ^ n * tree (some p) x o))) := by
  intro n
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm F).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hF.norm.aestronglyMeasurable]
  have := leafCost_pos r
  have := tree_nonneg (some p) x o
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have h1 := lintegral_mono_ae (hf.mono fun y hy => ENNReal.ofReal_le_ofReal hy)
  simp only [Real.norm_eq_abs]
  simp only [ENNReal.ofReal_mul hc] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  rw [ENNReal.ofReal_mul hc]
  exact h1.trans (mul_le_mul_right (marked_integral hp hr x o a) _)

end Orient.Thin.Cluster
