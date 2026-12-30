import Orient.Swap.Wall
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

noncomputable section
open Set Filter Real Topology
open scoped Classical ContDiff
namespace Orient.Swap.Jet.WallJets

def scale (u : ℝ) := 1 + |log u|

lemma one_scale (u : ℝ) : 1 ≤ scale u := le_add_of_nonneg_right (abs_nonneg _)

lemma scale_nn (u : ℝ) : 0 ≤ scale u := zero_le_one.trans (one_scale _)

lemma increase {K L u : ℝ} {m n : ℕ} (hk : 0 ≤ K) (h : K ≤ L) (e : m ≤ n) (hu : 0 ≤ u) :
    K * scale u ^ m * u ≤ L * scale u ^ n * u :=
  mul_le_mul_of_nonneg_right (mul_le_mul h (pow_le_pow_right₀ (one_scale u) e)
    (pow_nonneg (scale_nn _) _) (hk.trans h)) hu

def Control (x : ℝ) (f u : ℝ → ℝ) :=
  ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, |u y| ≤ K * scale (f y) ^ m * f y

structure Relative (x : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffAt ℝ 9 f x
  nn : ∀ᶠ y in 𝓝 x, 0 ≤ f y
  bound : ∀ i : ℕ, i ≤ 8 → Control x f (iteratedDeriv i f)

variable {x : ℝ} {f g u v : ℝ → ℝ}

lemma Control.congr (h : Control x f u) (e : v =ᶠ[𝓝 x] u) : Control x f v := by
  obtain ⟨K,m,k,b⟩ := h
  refine ⟨K,m,k,?_⟩
  filter_upwards [b,e] with y hy ey
  rwa [ey]

lemma Relative.congr (h : Relative x f) (e : g =ᶠ[𝓝 x] f) : Relative x g := by
  refine ⟨h.smooth.congr_of_eventuallyEq e,?_,fun i hi => ?_⟩
  · filter_upwards [h.nn,e] with y hy ey
    rwa [ey]
  obtain ⟨K,m,k,b⟩ := h.bound i hi
  refine ⟨K,m,k,?_⟩
  filter_upwards [b,e,e.iteratedDeriv i] with y hy ey dy
  rwa [ey,dy]

lemma Control.add (h : Control x f u) (k : Control x f v) (hn : ∀ᶠ y in 𝓝 x, 0 ≤ f y) :
    Control x f (fun y => u y + v y) := by
  obtain ⟨K,m,hK,b⟩ := h
  obtain ⟨L,n,hL,c⟩ := k
  refine ⟨K+L,max m n,add_nonneg hK hL,?_⟩
  filter_upwards [b,c,hn] with y a d p
  rw [add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (a.trans (increase hK le_rfl (le_max_left _ _) p))
    (d.trans (increase hL le_rfl (le_max_right _ _) p)))

lemma Control.sum {ι : Type} (s : Finset ι) (z : ι → ℝ → ℝ)
    (hn : ∀ᶠ y in 𝓝 x, 0 ≤ f y) (hz : ∀ i ∈ s, Control x f (z i)) :
    Control x f (fun y => ∑ i ∈ s, z i y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hz i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))) hn

lemma Control.mul_cont (h : Control x f u) (hv : ContinuousAt v x) :
    Control x f (fun y => u y * v y) := by
  obtain ⟨K,m,hK,b⟩ := h
  refine ⟨K*(|v x|+1),m,by positivity,?_⟩
  filter_upwards [b,hv.abs.eventually (gt_mem_nhds (lt_add_one |v x|))] with y a d
  rw [abs_mul]
  exact (mul_le_mul a (le_of_lt d) (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq (by ring)

-- Local upper bounds for both factors prevent cancellation of large negative
-- logarithms by large positive ones.
private lemma log_product {s t M : ℝ} (hs : 0 < s) (ht : 0 < t) (ms : s ≤ M) (mt : t ≤ M) :
    scale s ≤ (1+M)*scale (s*t) := by
  have a := (log_le_self hs.le).trans ms
  have b := (log_le_self ht.le).trans mt
  have d : |log s| ≤ M + |log (s*t)| := by
    rw [log_mul hs.ne' ht.ne']
    exact abs_le.mpr ⟨by linarith only [b,neg_le_abs (log s+log t)],
      by linarith only [a,abs_nonneg (log s+log t)]⟩
  unfold scale
  linarith only [d,mul_nonneg (hs.le.trans ms) (abs_nonneg (log (s*t)))]

private lemma scale_product {s t K L M : ℝ} {m n : ℕ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ms : s ≤ M) (mt : t ≤ M) (hk : 0 ≤ K) (hl : 0 ≤ L) :
    K * scale s ^ m * s * (L * scale t ^ n * t) ≤
      K*L*(1+M)^(m+n) * scale (s*t)^(m+n) * (s*t) := by
  rcases hs.eq_or_lt with e|a
  · simp [← e]
  rcases ht.eq_or_lt with e|b
  · simp [← e]
  have p := log_product a b ms mt
  have q := log_product b a mt ms
  rw [mul_comm t s] at q
  calc
    _ ≤ K * ((1+M)*scale (s*t))^m * s * (L * ((1+M)*scale (s*t))^n * t) := by
      have := scale_nn s
      have := scale_nn t
      have := (scale_nn s).trans p
      gcongr
    _ = _ := by rw [pow_add,pow_add,mul_pow,mul_pow]; ring

lemma Control.mul (h : Control x f u) (k : Control x g v) (hf : Relative x f)
    (hg : Relative x g) : Control x (f*g) (fun y => u y * v y) := by
  obtain ⟨K,m,hK,b⟩ := h
  obtain ⟨L,n,hL,c⟩ := k
  let M := max (f x) (g x)+1
  have mx : f x < M := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have my : g x < M := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have mp := hf.nn.self_of_nhds.trans_lt mx
  refine ⟨K*L*(1+M)^(m+n),m+n,by positivity,?_⟩
  filter_upwards [b,c,hf.nn,hg.nn,hf.smooth.continuousAt.eventually (gt_mem_nhds mx),
    hg.smooth.continuousAt.eventually (gt_mem_nhds my)] with y a d s t ms mt
  rw [abs_mul]
  exact (mul_le_mul a d (abs_nonneg _) ((abs_nonneg _).trans a)).trans
    (scale_product s t (le_of_lt ms) (le_of_lt mt) hK hL)

lemma order_lt {i : ℕ} (hi : i ≤ 8) : (i : WithTop ℕ∞) < 9 := by
  exact_mod_cast (show i < 9 by omega)

lemma jet_cont (h : ContDiffAt ℝ 9 f x) {i : ℕ} (hi : i ≤ 8) :
    ContinuousAt (iteratedDeriv i f) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).symm.continuous.continuousAt.comp
    (h.differentiableAt_iteratedFDeriv (order_lt hi)).continuousAt

lemma positive (h : ContDiffAt ℝ 9 f x) (p : 0 < f x) : Relative x f := by
  have pos := h.continuousAt.eventually (lt_mem_nhds p)
  refine ⟨h,pos.mono fun _ hy => le_of_lt hy,fun i hi => ?_⟩
  let u (y : ℝ) := |iteratedDeriv i f y| / f y
  have hu : ContinuousAt u x := (jet_cont h hi).abs.div h.continuousAt p.ne'
  refine ⟨|u x|+1,0,by positivity,?_⟩
  filter_upwards [pos,hu.eventually (gt_mem_nhds (lt_add_of_le_of_pos (le_abs_self (u x))
    zero_lt_one))] with y hy b
  rw [pow_zero,mul_one]
  exact (div_le_iff₀ hy).mp (le_of_lt b)

lemma zero (x : ℝ) : Relative x (fun _ => 0) := by
  exact ⟨contDiffAt_const,by simp,fun _ _ => ⟨0,0,le_rfl,by simp [iteratedDeriv_fun_const_zero]⟩⟩

lemma Relative.mul (hf : Relative x f) (hg : Relative x g) : Relative x (f*g) := by
  have nn : ∀ᶠ y in 𝓝 x, 0 ≤ (f*g) y := (hf.nn.and hg.nn).mono fun _ h => mul_nonneg h.1 h.2
  refine ⟨hf.smooth.mul hg.smooth,nn,fun n hn => ?_⟩
  let z := fun i y => (n.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (n-i) g y
  refine (Control.sum (Finset.range (n+1)) z nn ?_).congr ?_
  · intro i hi
    have a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have d := (hf.bound i (a.trans hn)).mul (hg.bound (n-i) (by omega)) hf hg
    refine (d.mul_cont (continuousAt_const (y := (n.choose i:ℝ)))).congr ?_
    exact .of_forall fun y => by unfold z; ring
  filter_upwards [hf.smooth.eventually (by norm_num),hg.smooth.eventually (by norm_num)]
    with y a b
  exact iteratedDeriv_mul (a.of_le (order_lt hn).le) (b.of_le (order_lt hn).le)

end Orient.Swap.Jet.WallJets
