import Orient.Swap.Raw.Point

/-! At the separation boundary a fourth order zero suffices for every
derivative: on the open side each derivative obeys the same logarithmic
estimate in the original density. -/
noncomputable section
open LJ Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet

private lemma loss_root {R : ℝ} (hr : 0 ≤ R) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, loss R d x * x ≤ C*√x := by
  let H := R^d
  have nn : 0 ≤ H := by unfold H; positivity
  refine ⟨H*2^d*d.factorial*exp ((1+H)/2),by positivity,fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with e|p
  · simp [← e]
  have h := sub_nonneg.mpr ((log_nonpos hx.1 hx.2).trans nn)
  let y := (1+(H-log x))/2
  have py : 0 ≤ y := by unfold y; positivity
  have k := (div_le_iff₀ (by positivity : 0 < (d.factorial:ℝ))).mp (pow_div_factorial_le_exp y py d)
  have e : exp y * x = exp ((1+H)/2) * √x := by
    rw [← exp_log p,← exp_add,← exp_log (sqrt_pos.mpr (exp_pos (log x))),← exp_add,
      log_sqrt (exp_pos _).le,log_exp]
    unfold y
    ring_nf
  change H*(1+max 0 (H-log x))^d*x ≤ _
  rw [max_eq_right h,show 1+(H-log x) = 2*y by unfold y; ring,mul_pow]
  calc
    _ ≤ H*(2^d*(exp y*d.factorial))*x := by gcongr
    _ = H*2^d*d.factorial*(exp y*x) := by ring
    _ = _ := by rw [e]; ring

private lemma quadratic_zero {g : ℝ → ℝ} {K : ℝ} (z : g 0 = 0)
    (h : ∀ᶠ t in 𝓝 0, |g t| ≤ K*t^2) : HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
  have lim : Tendsto (fun t : ℝ => K*|t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => K*|t|) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := {0}ᶜ) |>.tendsto
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ne
  have n : t ≠ 0 := ne
  simp only [zero_add,z,sub_zero,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_inv]
  rw [inv_mul_le_iff₀ (abs_pos.mpr n),mul_left_comm,← pow_two,sq_abs]
  exact ht

def flatLine (g : Fun) (u : Map) (o : Dir) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in 𝓝 0, |g (line u o t)| ≤ K*t^4

private lemma flat_partial {g h : Fun} {R : ℝ} {d : ℕ} {u : Map} {o : Dir}
    (hr : 0 ≤ R) (zero : h u = 0) (flat : flatLine g u o)
    (le : ∀ᶠ v in 𝓝 u, |h v| ≤ loss R d |g v| * |g v|) :
    HasDerivAt (fun t => h (line u o t)) 0 0 := by
  obtain ⟨K,hk,m⟩ := flat
  obtain ⟨C,hc,b⟩ := loss_root hr d
  have small : ∀ᶠ t : ℝ in 𝓝 0, K*t^4 ≤ 1 :=
    (show Continuous (fun t : ℝ => K*t^4) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by norm_num : K*(0:ℝ)^4 < 1))
  refine quadratic_zero (K := C*√K) (by rw [at_zero,zero]) ?_
  filter_upwards [(line_limit u o).eventually le,m,small] with t ht h₁ h₂
  refine (ht.trans (b _ ⟨abs_nonneg _,h₁.trans h₂⟩)).trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₁) hc).trans_eq ?_)
  rw [Real.sqrt_mul hk,show t^4 = (t^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),mul_assoc]

theorem flat_extension {X : Cloud} {g : Fun} {R : ℝ} {d k : ℕ} (hr : 0 ≤ R)
    (near : ∀ᶠ u in 𝓝 (id : Map),
      Here X u k g (loss R d |g u| * |g u|) ∨
        (g u = 0 ∧ ∀ o, Allowed X o → flatLine g u o)) :
    Bound X k g (loss R d |g id| * |g id|) := by
  have cols (l : Word) (len : l.length ≤ k) (mem : ∀ o ∈ l, Allowed X o) :
      ∀ᶠ u in 𝓝 (id : Map), |Run.partials l g u| ≤ loss R d |g u| * |g u| ∧
        (l.length < k → ∀ o, Allowed X o →
          DifferentiableAt ℝ (fun t => Run.partials l g (line u o t)) 0 ∧
          |diff o (Run.partials l g) u| ≤ loss R d |g u| * |g u|) := by
    induction l with
    | nil =>
      have bound : ∀ᶠ u in 𝓝 (id : Map), |g u| ≤ loss R d |g u| * |g u| :=
        near.mono fun _ h => h.elim Here.value fun z => by simp [z.1]
      filter_upwards [near,bound.eventually_nhds] with u hu h
      refine ⟨h.self_of_nhds,fun hl o ho => ?_⟩
      rcases hu with good|bad
      · exact ⟨(good.words [] len mem).2 hl o ho,
          (good.words [o] hl (by simpa using ho)).1⟩
      have z := flat_partial hr bad.1 (bad.2 o ho) h
      exact ⟨z.differentiableAt,by rw [Run.partials,diff,z.deriv,bad.1]; simp⟩
    | cons i l ih =>
      obtain ⟨hi,m⟩ := List.forall_mem_cons.mp mem
      have lt : l.length < k := len
      have bound := (ih lt.le m).mono fun u h => (h.2 lt i hi).2
      filter_upwards [near,bound.eventually_nhds] with u hu h
      refine ⟨h.self_of_nhds,fun hl o ho => ?_⟩
      rcases hu with good|bad
      · exact ⟨(good.words _ len mem).2 hl o ho,
          (good.words (o::i::l) hl (List.forall_mem_cons.mpr ⟨ho,mem⟩)).1⟩
      have zero : Run.partials (i::l) g u = 0 := abs_nonpos_iff.mp
        ((show |Run.partials (i::l) g u| ≤ _ from h.self_of_nhds).trans (by simp [bad.1]))
      have z := flat_partial hr zero (bad.2 o ho) h
      exact ⟨z.differentiableAt,by rw [diff,z.deriv,bad.1]; simp⟩
  exact Words.bound fun l len mem => ⟨(cols l len mem).self_of_nhds.1,
    fun hl o ho => (cols l len mem).mono fun _ h => (h.2 hl o ho).1⟩

end Orient.Swap.Jet
