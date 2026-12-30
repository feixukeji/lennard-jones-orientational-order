import Orient.Swap.Incoming

/-! A finite-order coordinate derivative bound at the identity. Only the
derivative rules, not their bounds, are needed on a neighbourhood. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet

abbrev Map := Plane → Plane
abbrev Fun := Map → ℝ
abbrev Dir := Plane × Fin 2
def line (u : Map) (o : Dir) (t : ℝ) :=
  Function.update u o.1 (u o.1 + t • EuclideanSpace.single o.2 (1:ℝ))
def Allowed (X : Cloud) (o : Dir) := ∃ x ∈ X, x.1 = o.1

@[simp] lemma at_zero (u : Map) (o : Dir) : line u o 0 = u := by simp [line]

lemma line_limit (u : Map) (o : Dir) : Tendsto (line u o) (𝓝 0) (𝓝 u) := by
  have h : Continuous (line u o) := continuous_const.update o.1 (by fun_prop)
  simpa only [ContinuousAt,at_zero] using h.continuousAt (x := 0)

def diff (o : Dir) (f : Fun) (u : Map) := deriv (fun t => f (line u o t)) 0

def SmoothAt (X : Cloud) (f : Fun) :=
  ∀ o, Allowed X o → ∀ᶠ u in 𝓝 (id : Map), DifferentiableAt ℝ (fun t => f (line u o t)) 0

def Bound (X : Cloud) : ℕ → Fun → ℝ → Prop
  | 0, f, A => |f id| ≤ A
  | k+1, f, A => |f id| ≤ A ∧ SmoothAt X f ∧
      ∀ o, Allowed X o → Bound X k (diff o f) A

variable {X : Cloud} {f g : Fun} {A B : ℝ} {k : ℕ}

lemma Bound.value (b : Bound X k f A) : |f id| ≤ A := by
  cases k <;> rw [Bound] at b
  · exact b
  exact b.1

lemma Bound.nonneg (b : Bound X k f A) : 0 ≤ A := (abs_nonneg _).trans b.value

lemma Bound.weaken (b : Bound X k f A) (le : A ≤ B) : Bound X k f B := by
  induction k generalizing f with
  | zero => exact b.value.trans le
  | succ k ih =>
    rw [Bound] at b ⊢
    exact ⟨b.1.trans le,b.2.1,fun i h => ih (b.2.2 i h)⟩

lemma Bound.down (b : Bound X (k+1) f A) : Bound X k f A := by
  induction k generalizing f with
  | zero => exact b.value
  | succ k ih =>
    rw [Bound] at b ⊢
    exact ⟨b.1,b.2.1,fun i h => ih (b.2.2 i h)⟩

lemma Bound.congr (b : Bound X k f A) (e : f =ᶠ[𝓝 (id : Map)] g) : Bound X k g A := by
  induction k generalizing f g with
  | zero => rw [Bound,← e.eq_of_nhds]; exact b.value
  | succ k ih =>
    rw [Bound] at b ⊢
    refine ⟨by rw [← e.eq_of_nhds]; exact b.1,fun i h => ?_,fun i h => ih (b.2.2 i h) ?_⟩
    · filter_upwards [e.eventuallyEq_nhds,b.2.1 i h] with u hu d
      exact d.congr_of_eventuallyEq (hu.comp_tendsto (line_limit u i)).symm
    filter_upwards [e.eventuallyEq_nhds] with u hu
    exact (hu.comp_tendsto (line_limit u i)).deriv_eq

lemma Bound.add (b : Bound X k f A) (c : Bound X k g B) :
    Bound X k (fun u => f u + g u) (A+B) := by
  have e := (abs_add_le _ _).trans (add_le_add b.value c.value)
  induction k generalizing f g with
  | zero => exact e
  | succ k ih =>
    rw [Bound] at b c ⊢
    refine ⟨e,fun i h => ?_,fun i h => ?_⟩
    · filter_upwards [b.2.1 i h,c.2.1 i h] with u hu hv
      exact hu.add hv
    have d := b.2.2 i h
    have t := c.2.2 i h
    refine (ih d t ((abs_add_le _ _).trans (add_le_add d.value t.value))).congr ?_
    filter_upwards [b.2.1 i h,c.2.1 i h] with u hu hv
    exact (hu.hasDerivAt.add hv.hasDerivAt).deriv.symm

lemma Bound.mul (b : Bound X k f A) (c : Bound X k g B) :
    Bound X k (fun u => f u*g u) (2^k*(A*B)) := by
  induction k generalizing f g with
  | zero =>
    rw [Bound,abs_mul,pow_zero,one_mul]
    exact mul_le_mul b.value c.value (abs_nonneg _) b.nonneg
  | succ k ih =>
    have p := b.nonneg
    have q := c.nonneg
    have d := b.down
    have t := c.down
    rw [Bound] at b c ⊢
    refine ⟨?_,fun i h => ?_,fun i h => ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul b.1 c.1 (abs_nonneg _) p).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    · filter_upwards [b.2.1 i h,c.2.1 i h] with u hu hv
      exact hu.mul hv
    refine (((ih (b.2.2 i h) t).add (ih d (c.2.2 i h))).weaken (by
      rw [pow_succ]; exact le_of_eq (by ring))).congr ?_
    filter_upwards [b.2.1 i h,c.2.1 i h] with u hu hv
    have w := (hu.hasDerivAt.mul hv.hasDerivAt).deriv
    simp only [at_zero] at w
    exact w.symm

lemma Bound.neg (b : Bound X k f A) : Bound X k (fun u => -f u) A := by
  induction k generalizing f with
  | zero => rw [Bound,abs_neg]; exact b.value
  | succ k ih =>
    rw [Bound] at b ⊢
    refine ⟨by rw [abs_neg]; exact b.1,fun i h => ?_,fun i h => ?_⟩
    · filter_upwards [b.2.1 i h] with u hu
      exact hu.neg
    refine (ih (b.2.2 i h)).congr ?_
    filter_upwards [b.2.1 i h] with u hu
    exact hu.hasDerivAt.neg.deriv.symm

lemma Bound.partial (b : Bound X k f A) (ops : Word) (len : ops.length ≤ k)
    (mem : ∀ o ∈ ops, Allowed X o) : |Run.partials ops f id| ≤ A := by
  have chain (l : Word) (o : Dir) (g : Fun) :
      Run.partials (l ++ [o]) g = Run.partials l (diff o g) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.cons_append,Run.partials,ih]
  induction ops using List.reverseRecOn generalizing f k with
  | nil => exact b.value
  | append_singleton l o ih =>
    simp only [List.length_append,List.length_singleton] at len
    cases k with
    | zero => omega
    | succ k =>
      rw [Bound] at b
      rw [chain]
      exact ih (b.2.2 o (mem o (by simp))) (by omega) fun i hi => mem _ (by simp [hi])

end Orient.Swap.Jet
