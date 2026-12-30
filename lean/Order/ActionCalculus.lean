import Order.SectorPartials
import Order.NormalizerJetsContinuous

/-! Differentiation of a kernel times a sector function. At a collision
the kernel and all its derivatives vanish. A sector function can therefore
be evaluated without specifying derivatives on the collision set. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Action
open Swap.Jet

variable {X : Cloud} {k : ℕ} {g h : Fun} {K M : ℝ} {u : Map}

def ContWords (X : Cloud) (k : ℕ) (g : Fun) :=
  ∀ ops : Swap.Word, ops.length ≤ k → (∀ o ∈ ops, Allowed X o) →
    ContinuousAt (Run.partials ops g) id

def RegularAt (X : Cloud) (k : ℕ) (g : Fun) (K : ℝ) :=
  Bound X k g K ∧ ContWords X k g

lemma ContWords.down (b : ContWords X (k+1) g) : ContWords X k g :=
  fun l hl => b l (Nat.le_succ_of_le hl)

lemma append_diff (l : Swap.Word) (o : Dir) (g : Fun) :
    Run.partials (l ++ [o]) g = Run.partials l (diff o g) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,Run.partials,ih]

lemma ContWords.partial (b : ContWords X (k+1) g) (o) (ho : Allowed X o) :
    ContWords X k (diff o g) := by
  intro l len mem
  rw [← append_diff]
  exact b _ (by simpa using len) (fun i hi => (List.mem_append.mp hi).elim (mem i)
    fun h => (List.mem_singleton.mp h).symm ▸ ho)

lemma continuous_succ (c : ContinuousAt g id)
    (d : ∀ i, Allowed X i → ContWords X k (diff i g)) : ContWords X (k+1) g := by
  intro l len mem
  induction l using List.reverseRecOn with
  | nil => exact c
  | append_singleton l o _ =>
    rw [append_diff]
    exact d o (mem _ (by simp)) l (by simpa using len) (fun i h => mem i (List.mem_append_left _ h))

lemma diff_congr (e : g =ᶠ[𝓝 (id : Map)] h) (i : Dir) :
    diff i g =ᶠ[𝓝 (id : Map)] diff i h :=
  e.eventuallyEq_nhds.mono fun _ hu => (hu.comp_tendsto (line_limit _ i)).deriv_eq

lemma partials_congr (e : g =ᶠ[𝓝 (id : Map)] h) (l : Swap.Word) :
    Run.partials l g =ᶠ[𝓝 (id : Map)] Run.partials l h := by
  induction l with
  | nil => exact e
  | cons i l ih => exact diff_congr ih i

lemma ContWords.congr (b : ContWords X k g) (e : g =ᶠ[𝓝 (id : Map)] h) :
    ContWords X k h :=
  fun l len mem => (b l len mem).congr (partials_congr e l)

lemma RegularAt.congr (b : RegularAt X k g K) (e : g =ᶠ[𝓝 (id : Map)] h) :
    RegularAt X k h K := ⟨b.1.congr e,b.2.congr e⟩

lemma RegularAt.weaken (b : RegularAt X k g K) (le : K ≤ M) :
    RegularAt X k g M := ⟨b.1.weaken le,b.2⟩

lemma RegularAt.add (a : RegularAt X k g K) (b : RegularAt X k h M) :
    RegularAt X k (fun v => g v + h v) (K+M) := by
  refine ⟨a.1.add b.1,?_⟩
  induction k generalizing g h with
  | zero =>
    intro l len _
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact (a.2 [] (by simp) (by simp)).add (b.2 [] (by simp) (by simp))
  | succ k ih =>
    refine continuous_succ ((a.2 [] (by simp) (by simp)).add (b.2 [] (by simp) (by simp))) ?_
    intro o ho
    have d := a.1
    have e := b.1
    rw [Bound] at d e
    refine (ih ⟨d.2.2 o ho,a.2.partial o ho⟩ ⟨e.2.2 o ho,b.2.partial o ho⟩).congr ?_
    filter_upwards [d.2.1 o ho,e.2.1 o ho] with v dg dh
    exact (dg.hasDerivAt.add dh.hasDerivAt).deriv.symm

lemma here_down (a : Here X u (k+1) g K) : Here X u k g K := by
  induction k generalizing g with
  | zero => exact a.value
  | succ k ih =>
    rw [Here] at a ⊢
    exact ⟨a.1,fun o ho => ⟨(a.2 o ho).1,ih (a.2 o ho).2⟩⟩

def Compatible (X : Cloud) (k : ℕ) (g h : Fun) (M : ℝ) :=
  (∀ᶠ v in 𝓝 (id : Map), Here X v k g 0 ∨ Here X v k h M) ∧
    (Here X id k g 0 ∨ ContWords X k h)

lemma Compatible.down (a : Compatible X (k+1) g h M) : Compatible X k g h M :=
  ⟨a.1.mono fun _ i => i.imp here_down here_down,a.2.imp here_down ContWords.down⟩

lemma Compatible.left (a : Compatible X (k+1) g h M) (o) (ho : Allowed X o) :
    Compatible X k (diff o g) h M := by
  have d {v} (b : Here X v (k+1) g 0) : Here X v k (diff o g) 0 := by
    rw [Here] at b
    exact (b.2 o ho).2
  exact ⟨a.1.mono fun _ i => i.imp d here_down,a.2.imp d ContWords.down⟩

lemma Compatible.right (a : Compatible X (k+1) g h M) (o) (ho : Allowed X o) :
    Compatible X k g (diff o h) M := by
  have d {v} (b : Here X v (k+1) h M) : Here X v k (diff o h) M := by
    rw [Here] at b
    exact (b.2 o ho).2
  exact ⟨a.1.mono fun _ i => i.imp here_down d,
    a.2.imp here_down (fun b => b.partial o ho)⟩

lemma Compatible.bound (a : Compatible X k g h M) :
    ∀ᶠ v in 𝓝 (id : Map), |g v*h v| ≤ |g v| * M := by
  filter_upwards [a.1] with v hv
  rcases hv with z|b
  · simp [abs_nonpos_iff.mp z.value]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left b.value (abs_nonneg _)

lemma Compatible.cont (a : Compatible X k g h M) (b : ContWords X k g) :
    ContinuousAt (fun v => g v*h v) id := by
  have c : ContinuousAt g id := b [] (by simp) (by simp)
  rcases a.2 with z|d
  · have e := abs_nonpos_iff.mp z.value
    rw [ContinuousAt,e,zero_mul,tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) a.bound
      (by simpa only [e,abs_zero,zero_mul] using c.abs.tendsto.mul_const M)
  exact c.mul (show ContinuousAt h id from d [] (by simp) (by simp))

private lemma product_deriv (a : Compatible X (k+1) g h M)
    (b : Bound X (k+1) g K) (o) (ho : Allowed X o) :
    ∀ᶠ v in 𝓝 (id : Map), HasDerivAt (fun s => g (line v o s)*h (line v o s))
      (diff o g v * h v + g v * diff o h v) 0 := by
  rw [Bound] at b
  filter_upwards [a.1,a.bound.eventually_nhds,b.2.1 o ho] with v hv bound dg
  rcases hv with z|dh
  · rw [Here] at z
    have e := abs_nonpos_iff.mp z.1
    have d := abs_nonpos_iff.mp (z.2 o ho).2.value
    rw [e,d,zero_mul,zero_mul,zero_add,hasDerivAt_iff_tendsto_slope_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    have lim : HasDerivAt (fun s => g (line v o s)) (diff o g v) 0 := dg.hasDerivAt
    rw [d] at lim
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero] at lim
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using lim.mul_const M)
    filter_upwards [((line_limit v o).eventually bound).filter_mono nhdsWithin_le_nhds] with t ht
    simp only [zero_add,at_zero,e,zero_mul,sub_zero,smul_eq_mul,Real.norm_eq_abs,abs_mul,
      mul_assoc]
    rw [abs_mul] at ht
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  rw [Here] at dh
  have e := dg.hasDerivAt.mul (dh.2 o ho).1.hasDerivAt
  rw [at_zero] at e
  exact e

theorem clipped_product (a : RegularAt X k g K) (b : Compatible X k g h M) (nn : 0 ≤ M) :
    RegularAt X k (fun v => g v*h v) (2^k*(K*M)) := by
  have val := b.bound.self_of_nhds.trans (mul_le_mul_of_nonneg_right a.1.value nn)
  have cont := b.cont a.2
  induction k generalizing g h with
  | zero =>
    refine ⟨by rw [Bound,pow_zero,one_mul]; exact val,?_⟩
    intro l len _
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact cont
  | succ k ih =>
    have base : RegularAt X k g K := ⟨a.1.down,a.2.down⟩
    have rule (o) (ho : Allowed X o) := product_deriv b a.1 o ho
    have step (o) (ho : Allowed X o) :
        RegularAt X k (diff o (fun v => g v*h v)) (2^(k+1)*(K*M)) := by
      have d := a.1
      rw [Bound] at d
      have dg : RegularAt X k (diff o g) K := ⟨d.2.2 o ho,a.2.partial o ho⟩
      have left := b.left o ho
      have right := b.right o ho
      have α := ih dg left
        (left.bound.self_of_nhds.trans (mul_le_mul_of_nonneg_right dg.1.value nn)) (left.cont dg.2)
      have β := ih base right
        (right.bound.self_of_nhds.trans (mul_le_mul_of_nonneg_right base.1.value nn))
        (right.cont base.2)
      exact ((α.add β).weaken (le_of_eq (by ring))).congr
        ((rule o ho).mono fun _ r => r.deriv.symm)
    refine ⟨?_,continuous_succ cont fun o ho => (step o ho).2⟩
    rw [Bound]
    exact ⟨val.trans (le_mul_of_one_le_left (mul_nonneg a.1.nonneg nn) (one_le_pow₀ (by norm_num))),
      fun o ho => (rule o ho).mono fun _ r => r.differentiableAt,fun o ho => (step o ho).1⟩

end Orient.Evo.Action
