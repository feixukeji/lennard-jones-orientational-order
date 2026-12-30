import Orient.Swap.Raw.Move
import Orient.Swap.Raw.Dominated

/-! A pointwise version of `Bound`. Transport these estimates to the
whole open sector before taking any integral. -/
noncomputable section
open LJ Set Filter Topology Orient.Concrete
open scoped Classical
namespace Orient.Swap.Jet

def Here (X : Cloud) (u : Map) : ℕ → Fun → ℝ → Prop
  | 0, g, K => |g u| ≤ K
  | k+1, g, K => |g u| ≤ K ∧ ∀ o, Allowed X o →
      DifferentiableAt ℝ (fun t => g (line u o t)) 0 ∧ Here X u k (diff o g) K

variable {C X : Cloud} {u : Map} {k : ℕ} {g : Fun} {K M : ℝ}

lemma Bound.here (b : Bound X k g K) : Here X id k g K := by
  induction k generalizing g with
  | zero => exact b.value
  | succ k ih =>
    rw [Here]
    rw [Bound] at b
    exact ⟨b.1,fun o h => ⟨(b.2.1 o h).self_of_nhds,ih (b.2.2 o h)⟩⟩

lemma Here.value (b : Here X u k g K) : |g u| ≤ K := by
  cases k <;> rw [Here] at b
  · exact b
  exact b.1

lemma Here.weaken (b : Here X u k g K) (h : K ≤ M) : Here X u k g M := by
  induction k generalizing g with
  | zero => exact b.value.trans h
  | succ k ih =>
    rw [Here] at b ⊢
    exact ⟨b.1.trans h,fun o hi => ⟨(b.2 o hi).1,ih (b.2 o hi).2⟩⟩

lemma here_zero (x : Cloud) (v : Map) (n : ℕ) : Here x v n (fun _ => 0) 0 := by
  induction n with
  | zero => rw [Here,abs_zero]
  | succ n ih =>
    rw [Here]
    refine ⟨by simp,fun o _ => ⟨differentiableAt_const _,?_⟩⟩
    rw [show diff o (fun _ => 0) = (fun _ => 0) by funext u; simp [diff]]
    exact ih

lemma Here.words (b : Here X u k g K) (ops : Word) (len : ops.length ≤ k)
    (mem : ∀ o ∈ ops, Allowed X o) :
    |Run.partials ops g u| ≤ K ∧ (ops.length < k → ∀ o, Allowed X o →
      DifferentiableAt ℝ (fun t => Run.partials ops g (line u o t)) 0) := by
  induction ops using List.reverseRecOn generalizing k g with
  | nil =>
    refine ⟨b.value,fun h o ho => ?_⟩
    cases k with
    | zero => simp at h
    | succ k => rw [Here] at b; exact (b.2 o ho).1
  | append_singleton l o ih =>
    have e : Run.partials (l ++ [o]) g = Run.partials l (diff o g) := by
      clear len mem ih
      induction l with
      | nil => rfl
      | cons i l ih => simp only [List.cons_append,Run.partials,ih]
    simp only [List.length_append,List.length_singleton] at len
    cases k with
    | zero => omega
    | succ k =>
      rw [Here] at b
      simp only [e,List.length_append,List.length_singleton,Nat.succ_lt_succ_iff]
      exact ih (b.2 o (mem o (by simp))).2 (by omega) fun i hi => mem _ (by simp [hi])

lemma dom_of_here {α : Type} {w : α → Fun}
    (h : ∀ᶠ u in 𝓝 (id : Map), ∀ x, Here X u k (w x) K) : Dom X k w K := by
  intro ops len mem
  exact ⟨h.mono fun _ hu x => ((hu x).words ops len mem).1,
    fun hl o ho => h.mono fun _ hu x => ((hu x).words ops len mem).2 hl o ho⟩

lemma bound_of_here (h : ∀ᶠ u in 𝓝 (id : Map), ∃ M, Here X u k g M)
    (b : Here X id k g K) : Bound X k g K := by
  apply Words.bound
  intro ops len mem
  exact ⟨(b.words ops len mem).1,fun hl o ho => h.mono fun _ ⟨_,i⟩ => (i.words ops len mem).2 hl o ho⟩

variable {p : Period} {z : Plane} {j : ℕ} {r : Run}

lemma Here.pull (h : Ready p C u) (b : Here (Run.move p u C) id k g K) :
    Here X u k (g ∘ rebase p C u) K := by
  have val : |(g ∘ rebase p C u) u| ≤ K := by rw [Function.comp_apply,rebase_self]; exact b.value
  induction k generalizing g with
  | zero => exact val
  | succ k ih =>
    rw [Here] at b ⊢
    refine ⟨val,fun o _ => ?_⟩
    by_cases m : o.1 ∈ C.image Prod.fst
    · let i : Dir := (p.wrap (u o.1),o.2)
      have hi : Allowed (Run.move p u C) i := by
        obtain ⟨x,hx,e⟩ := Finset.mem_image.mp m
        exact ⟨_,Finset.mem_image_of_mem _ hx,congrArg (p.wrap ∘ u) e⟩
      have rule (v : Map) : (fun t => (g ∘ rebase p C u) (line v o t)) =
          (fun t => g (line (rebase p C u v) i t)) := by
        ext t
        rw [Function.comp_apply,rebase_line h,ite_eq_left m]
      have eq : diff o (g ∘ rebase p C u) = diff i g ∘ rebase p C u := by
        ext v
        rw [diff,rule]
        rfl
      rw [rule,rebase_self,eq]
      exact ⟨(b.2 i hi).1,ih (b.2 i hi).2 (by
        rw [Function.comp_apply,rebase_self]; exact (b.2 i hi).2.value)⟩
    have rule (v : Map) : (fun t => (g ∘ rebase p C u) (line v o t)) =
        (fun _ => g (rebase p C u v)) := by
      ext t
      rw [Function.comp_apply,rebase_line h,ite_eq_right m]
    have eq : diff o (g ∘ rebase p C u) = fun _ => 0 := by ext v; rw [diff,rule,deriv_const']
    rw [rule,eq]
    exact ⟨differentiableAt_const _,(here_zero X u k).weaken ((abs_nonneg _).trans b.1)⟩

def Pointwise (r : Run) (j d : ℕ) (p : Period) (z : Plane) :=
  ∀ C, r.sectorOK j p C → ∀ f : r.labels j C, ∀ A,
    let w := integrand r j p z C f.val A
    Here C id 7 w (loss (r.a.R j) d (w id) * w id)

lemma Pointwise.near {d : ℕ} (w : Pointwise r j d p z) (hη : 0 < r.a.η)
    (hc : r.sectorOK j p C) (f : r.labels j C) :
    ∀ᶠ u in 𝓝 (id : Map), ∀ A, let g := integrand r j p z C f.val A
      Here X u 7 g (loss (r.a.R j) d (g u) * g u) := by
  filter_upwards [sector_near hc hη] with u hu
  intro A g
  let f' := (⟨_,label_ready hu.1 f⟩ : r.labels j (Run.move p u C))
  let g' := integrand r j p z (Run.move p u C) f'.val A
  have e : g = g' ∘ rebase p C u := funext (integrand_rebase hu.1 z A f)
  rw [e,Function.comp_apply,rebase_self]
  exact Here.pull hu.1 (w _ hu.2 f' A)

end Orient.Swap.Jet
