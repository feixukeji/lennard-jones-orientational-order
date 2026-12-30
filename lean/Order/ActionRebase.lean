import Order.ActionCalculus
import Order.ActionCoefficient

/-! Pullbacks to the coordinates read by a transition. In particular, the
new marks are integration variables even if their positions were occupied
by particles removed in the transition. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Action
open Swap Swap.Jet

variable {r : Run} {j : ℕ} {p : Period} {z : Plane} {C D X A : Cloud} {u : Map}
  {K M : ℝ} {k : ℕ} {g : Fun} {w : Cloud → ℝ}

def Reads (X : Cloud) (g : Fun) :=
  ∀ u v : Map, (∀ x ∈ X.image Prod.fst, u x = v x) → g u = g v

lemma Reads.partials (read : Reads X g) (l : Swap.Word) : Reads X (Run.partials l g) := by
  induction l with
  | nil => exact read
  | cons o l ih =>
    intro u v e
    change diff o (Run.partials l g) u = diff o (Run.partials l g) v
    apply congrArg (fun F : ℝ → ℝ => deriv F 0)
    funext t
    refine ih _ _ fun x hx => ?_
    by_cases eq : x = o.1
    · subst x; simp only [line,Function.update_self,e _ hx]
    simp [line,eq,e _ hx]

lemma regular_of_next (read : Reads X g)
    (b : ∀ᶠ u in 𝓝 (id : Map), Here X u (k+1) g K) : RegularAt X k g K := by
  refine ⟨(bound_of_here (b.mono fun _ q => ⟨_,q⟩) b.self_of_nhds).down,?_⟩
  intro l len mem
  refine Normalizer.continuous_of_positions (B := K) (X.image Prod.fst) (read.partials l) ?_
  intro x hx i
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hx
  have allowed : Allowed X (x,i) := ⟨_,hy,e⟩
  filter_upwards [b] with v hv
  have small : l.length < k+1 := Nat.lt_succ_of_le len
  refine ⟨(hv.words l small.le mem).2 small _ allowed,?_⟩
  rw [Real.norm_eq_abs]
  exact (hv.words ((x,i)::l) small (List.forall_mem_cons.mpr ⟨allowed,mem⟩)).1

lemma rebase_cont (p : Period) (C : Cloud) (u : Map) : Continuous (rebase p C u) := by
  refine continuous_pi fun y => ?_
  unfold rebase
  by_cases ex : ∃ x ∈ C.image Prod.fst, p.wrap (u x) = y
  · simp only [dite_eq_left ex]
    exact continuous_const.add ((continuous_apply _).sub continuous_const)
  simp only [dite_eq_right ex]
  exact continuous_const

lemma constant_words (X : Cloud) (k : ℕ) (c : ℝ) : ContWords X k (fun _ => c) := by
  induction k generalizing c with
  | zero =>
    intro l h _
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact continuousAt_const
  | succ k ih =>
    refine continuous_succ continuousAt_const fun o _ => (ih 0).congr ?_
    exact .of_forall fun _ => by simp [diff]

lemma ContWords.pull (h : Ready p C id) (sub : Run.move p id C ⊆ A)
    (b : ContWords A k g) : ContWords X k (g ∘ rebase p C id) := by
  have base : ContinuousAt (g ∘ rebase p C id) id := by
    have c : ContinuousAt g id := b [] (by simp) (by simp)
    exact (show ContinuousAt g (rebase p C id id) by rwa [rebase_self]).comp
      (rebase_cont p C id).continuousAt
  induction k generalizing g with
  | zero =>
    intro l len _
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact base
  | succ k ih =>
    refine continuous_succ base fun o _ => ?_
    by_cases m : o.1 ∈ C.image Prod.fst
    · let i : Dir := (p.wrap (id o.1),o.2)
      have hi : Allowed A i := by
        obtain ⟨x,hx,e⟩ := Finset.mem_image.mp m
        exact ⟨_,sub (Finset.mem_image_of_mem _ hx),congrArg (p.wrap ∘ id) e⟩
      have eq : diff o (g ∘ rebase p C id) = diff i g ∘ rebase p C id := by
        funext v
        simp only [diff,Function.comp_apply,rebase_line h,ite_eq_left m,i]
      rw [eq]
      refine ih (b.partial i hi) ?_
      have t : ContinuousAt (diff i g) (rebase p C id id) := by
        rw [rebase_self]
        exact (b.partial i hi) [] (by simp) (by simp)
      exact t.comp (rebase_cont p C id).continuousAt
    refine (constant_words X k 0).congr (.of_forall fun v => ?_)
    simp [diff,rebase_line h,m]

lemma target_here (η : 0 < r.a.η) (b : sectorWords r j p w K) (h : Ready p C u)
    (good : r.sectorOK j p (Run.move p u C ∪ A)) (apart : Disjoint (Run.move p u C) A)
    (X : Cloud) :
    Here X u 7 (fun v => w (Run.move p v C ∪ A)) K ∧
      (u = id → ContWords X 7 (fun v => w (Run.move p v C ∪ A))) := by
  let B := Run.move p u C ∪ A
  have dom : ∀ x ∈ A, x.1 ∈ p.domain := fun _ hx => (good.2 _ (Finset.mem_union_right _ hx)).1
  have e : (fun v => w (Run.move p v C ∪ A)) =
      (fun v => w (Run.move p v B)) ∘ rebase p C u := by
    funext v
    rw [Function.comp_apply,show Run.move p (rebase p C u v) B =
      Run.move p (rebase p C u v) (Run.move p u C) ∪ Run.move p (rebase p C u v) A
      from Finset.image_union ..,move_rebase h (Finset.Subset.refl C),
      rebase_fixed η good.1 apart dom]
  rw [e]
  refine ⟨Here.pull h ((b.2 B good).1.subset Finset.subset_union_left),?_⟩
  rintro rfl
  exact ContWords.pull h Finset.subset_union_left (b.2 B good).2

lemma source_product (η : 0 < r.a.η) (b : sectorWords r j p w M)
    (hx : r.sectorOK j p X) (a : RegularAt X k g K) (le : k = 7) :
    RegularAt X k (fun v => g v*w (Run.move p v X)) (2^k*(K*M)) := by
  subst k
  refine clipped_product a ⟨?_,.inr (b.2 X hx).2⟩ ((abs_nonneg _).trans (b.1 ∅))
  filter_upwards [sector_near hx η] with v hv
  apply Or.inr
  have eq : (fun u => w (Run.move p u X)) =
      (fun u => w (Run.move p u (Run.move p v X))) ∘ rebase p X v :=
    funext fun u => congrArg w (move_rebase hv.1 (Finset.Subset.refl X) u).symm
  rw [eq]
  exact Here.pull hv.1 (b.2 _ hv.2).1

lemma coeff_rebase (h : Ready p (C ∪ D) u) (f : r.labels j C) (A : Cloud)
    (z : Plane) (t : ℝ) :
    r.coeff j p z t C D f.val A =
      r.coeff j p z t (Run.move p u C) (Run.move p u D) (relabel r j p f.val u) A ∘
        rebase p (C ∪ D) u := by
  funext v
  have e := moved_change h Finset.subset_union_left z f v
  let ν := moved r j p z C f.val v
  let d := Run.move p v D
  let F (μ : Channel) (b : Cloud) :=
    if ∀ x ∈ A, x.1 ∈ r.polygon j p μ then
      r.a.κ*r.a.β*r.old j p μ A*r.cutoff j (r.Zn j p μ)*r.refill j p μ b*r.gamma j p μ A*
        Real.exp (r.localH j p μ b - t*(r.exitRate j p (μ.2.1 ∪ A)-r.exitRate j p (μ.2.1 ∪ b)))
    else 0
  exact congrArg₂ F e.symm (move_rebase h Finset.subset_union_right v).symm

lemma coeff_reads (f : r.labels j C) (A D : Cloud) (z : Plane) (t : ℝ) (p : Period) :
    Reads (C ∪ D) (r.coeff j p z t C D f.val A) := by
  intro u v h
  have m (Y : Cloud) (s : Y ⊆ C ∪ D) : Run.move p u Y = Run.move p v Y :=
    Finset.image_congr fun x hx => Prod.ext
      (congrArg p.wrap (h x.1 (Finset.mem_image_of_mem Prod.fst (s hx)))) rfl
  have l : relabel r j p f.val u = relabel r j p f.val v := by
    funext i
    by_cases hi : i ∈ r.band j
    · obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
      simp only [relabel,ite_eq_left hi,e,h _ (Finset.mem_image_of_mem Prod.fst
        (Finset.mem_union_left D hx))]
    simp [relabel,hi]
  unfold relabel at l
  simp only [Run.coeff,m C Finset.subset_union_left,m D Finset.subset_union_right,l]

end Orient.Evo.Action
