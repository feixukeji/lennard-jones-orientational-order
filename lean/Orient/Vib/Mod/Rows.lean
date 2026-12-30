import Orient.Vib.Mod.Support
import Orient.Vib.Mod.Segment

/-! All polynomial incidence weights have uniformly bounded moments.
In particular one may pay the 26th moments before constructing a coupling. -/
noncomputable section
open MeasureTheory Real Finset Orient.Vib.FinVol Orient.Vib.Cpl
namespace Orient.Vib.Mod

lemma weighed_pow {ι : Type} (s : Finset ι) (f w : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hw : ∀ i, 0 ≤ w i) {B : ℝ} (h : ∑ i ∈ s, w i ≤ B)
    {p : ℕ} (hp : p ≠ 0) :
    (∑ i ∈ s, w i*f i)^p ≤ B^p * ∑ i ∈ s, f i ^ p := by
  have hb := (sum_nonneg fun i (_ : i ∈ s) => hw i).trans h
  rcases s.eq_empty_or_nonempty with rfl|e
  · simp [hp]
  obtain ⟨j,hj,m⟩ := exists_max_image s f e
  have u : ∑ i ∈ s, w i*f i ≤ B*f j := by
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (m i hi) (hw i)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right h (hf _)
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg (hw _) (hf _)) u p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => f i ^ p)
    (fun i _ => pow_nonneg (hf i) p) hj) (by positivity)

lemma incidence_decay (j u p : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (((2:ℝ)^j)^(u+4))^p * exp (-r*2^j) ≤
      (((u+4)*p+4).factorial:ℝ)*(1/16:ℝ)^j := by
  let s := (2:ℝ)^j
  let N := (u+4)*p+4
  have z : 0 < s := by unfold s; positivity
  have b : exp (-r*2^j) ≤ (exp s)⁻¹ := by
    rw [← exp_neg,exp_le_exp,neg_mul]
    exact neg_le_neg (le_mul_of_one_le_left z.le hr)
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [← pow_mul,show (1/16:ℝ)^j = (s^4)⁻¹ by
    unfold s; rw [pow_right_comm,one_div,inv_pow]; norm_num]
  have h := Real.pow_div_factorial_le_exp s z.le N
  rw [div_le_iff₀ (by positivity)] at h
  change s^((u+4)*p)*(exp s)⁻¹ ≤ (N.factorial:ℝ)*(s^4)⁻¹
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity),← pow_add]
  exact h.trans_eq (mul_comm _ _)

variable {M k : ℕ}

def strength (a : Params) (n : ℕ) (j : Idx M k) (z : Vec (dim M)) :=
  Radial.strength (Radial.join n) ‖wallOp a j z‖

def multiplierAt (a : Params) (n k u : ℕ) (i : Sites M) (z : Vec (dim M)) :=
  ∑ j ∈ incident i k, ((2:ℝ)^j.2.1.val)^u * strength a n j z

lemma strength_nn (a : Params) (n : ℕ) (j : Idx M k) (z : Vec (dim M)) :
    0 ≤ strength a n j z := Radial.positive (Radial.join_mem n).2 _

lemma strength_cont (a : Params) (n : ℕ) (j : Idx M k) :
    Continuous (strength a n j) := by
  have d := Radial.smooth (Radial.join_mem n).2
  exact ((d.continuous_deriv (by norm_num)).add
    ((contDiff_succ_iff_deriv (n := 1) |>.mp d).2.2.continuous_deriv_one)).comp
      (wallOp a j).continuous.norm

lemma mult_nn (a : Params) (n k u : ℕ) (i : Sites M) (z : Vec (dim M)) :
    0 ≤ multiplierAt a n k u i z :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (strength_nn _ _ j _)

lemma mult_cont (a : Params) (n k u : ℕ) (i : Sites M) :
    Continuous (multiplierAt a n k u i) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (strength_cont _ _ j)

lemma mult_pow (a : Params) (n k u : ℕ) (i : Sites M) (z : Vec (dim M)) {p : ℕ}
    (hp : p ≠ 0) :
    multiplierAt a n k u i z ^ p ≤ (24300:ℝ)^p *
      ∑ j ∈ incident i k, (((2:ℝ)^j.2.1.val)^(u+4))^p * strength a n j z ^ p := by
  let f := fun j : Idx M k => ((2:ℝ)^j.2.1.val)^(u+4) * strength a n j z
  let w := fun j : Idx M k => (1/16:ℝ)^j.2.1.val
  have g (j : Idx M k) : w j*f j = ((2:ℝ)^j.2.1.val)^u * strength a n j z := by
    unfold w f
    rw [pow_add,pow_right_comm _ _ 4,← mul_assoc,mul_left_comm,← mul_pow]
    norm_num
  have h := weighed_pow (incident i k) f w
    (fun j => mul_nonneg (by positivity) (strength_nn _ _ j _)) (fun _ => by unfold w; positivity)
    (incidence i k) hp
  simp_rw [g] at h
  simpa only [f,mul_pow,multiplierAt] using h

theorem multiplier_budget (tr : MidpointTransport) (bl : BrascampLieb)
    (u : ℕ) {p : ℕ} (hp : p ≠ 0) :
    ∃ K > 0, ∀ {M k : ℕ} {a : Params} {U : Correction} {x c C t : ℝ},
      Valid a U x c C M → 8*2^k ≤ M → 0 < t → 1 ≤ c*a.b^2/9216*a.β →
      ∀ n (i : Sites M), Budget (measure (regularBase a U k x n) t)
        (fun z => multiplierAt a n k u i z ^ p) K := by
  obtain ⟨A,hA,H⟩ := wall_strength tr bl hp
  let b := (((u+4)*p+4).factorial:ℝ)
  refine ⟨(24300:ℝ)^p*(A*b*24300),by unfold b; positivity,?_⟩
  intro M k a U x c C t h hm ht hr n i
  let P := measure (regularBase a U k x n (M := M)) t
  have m (j : Idx M k) : Budget P
      (fun z => (((2:ℝ)^j.2.1.val)^(u+4))^p * strength a n j z ^ p)
      (A*b*(1/16:ℝ)^j.2.1.val) := by
    refine ((H h hm ht n j).mul (by positivity)).mono ?_
    rw [mul_left_comm,neg_mul _ a.β,mul_assoc A b]
    exact mul_le_mul_of_nonneg_left (incidence_decay j.2.1.val u p hr) hA.le
  have g := ((Budget.sum (s := incident i k) fun j _ => m j).mono
    (show _ ≤ A*b*24300 by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (incidence i k) (by unfold b; positivity))).mul
        (by positivity : 0 ≤ (24300:ℝ)^p)
  refine g.major ?_ fun z => mult_pow a n k u i z hp
  exact g.1.mono_nonneg ((mult_cont a n k u i).pow p).aestronglyMeasurable
    (.of_forall fun _ => pow_nonneg (mult_nn _ _ _ _ _ _) _) (.of_forall fun z => mult_pow _ _ _ _ _ z hp)

end Orient.Vib.Mod
