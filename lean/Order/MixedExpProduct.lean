import Orient.Thin.Mixed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.List.Induction

/-! The two branches of the product rule retain the order of the
operations on each factor, including at repeated labels. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.MixedExp
open Thin

variable {k n : ℕ} {s : Set (Args k)} {f g : SectorFn k} {x : Args k}

lemma append (a b : List (Op k)) (f : SectorFn k) :
    mixed (a ++ b) f = mixed a (mixed b f) := by
  induction a with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨i,_|d⟩ <;> simp only [List.cons_append,mixed,ih]

lemma congr_on (hs : IsOpen s) (e : ∀ y ∈ s, ∀ A, f y A = g y A)
    (l : List (Op k)) (hx : x ∈ s) (A) : mixed l f x A = mixed l g x A := by
  induction l generalizing x A with
  | nil => exact e _ hx _
  | cons o l ih =>
    rcases o with ⟨i,_|d⟩
    · simp only [mixed,ih hx]
    rw [mixed_dir,mixed_dir]
    apply Filter.EventuallyEq.deriv_eq
    have hc : Continuous fun t : ℝ => x+t • dir i d := by fun_prop
    have h0 : x+(0:ℝ) • dir i d ∈ s := by simpa
    exact (hc.continuousAt.eventually (hs.eventually_mem h0)).mono fun _ hy => ih hy A

lemma scale (c : ℝ) (f : SectorFn k) (l : List (Op k)) (x : Args k) (A) :
    mixed l (fun y B => c * f y B) x A = c * mixed l f x A := by
  induction l generalizing x A with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨i,_|d⟩
    · simp only [mixed,ih,mul_sub]
    simp only [mixed_dir,ih,deriv_const_mul_field]

lemma add (hs : IsOpen s) (hf : SmoothOn n s f) (hg : SmoothOn n s g)
    (l : List (Op k)) (hl : l.length ≤ n) (hx : x ∈ s) (A) :
    mixed l (fun y B => f y B + g y B) x A = mixed l f x A + mixed l g x A := by
  have h : SmoothOn n s (fun y B => (-1:ℝ) * g y B) :=
    fun B => contDiffOn_const.mul (hg B)
  have e := mixed_sub hs hf h l hl hx A
  rw [scale] at e
  simpa only [neg_one_mul,sub_neg_eq_add] using e

def face (o : Op k) (A : Finset (Fin k)) := if o.2 = none then A.erase o.1 else A

lemma on_face (o : Op k) (g : SectorFn k) (l : List (Op k)) (x : Args k) (A) :
    mixed l (fun y B => g y (face o B)) x A = mixed l g x (face o A) := by
  rcases o with ⟨i,_|d⟩
  · exact mixed_erase g l x A i
  rfl

lemma line_diff (hs : IsOpen s) (hf : SmoothOn (n+1) s f) (hx : x ∈ s)
    (v : Args k) (A) : DifferentiableAt ℝ (fun t : ℝ => f (x+t • v) A) 0 :=
  (line_zero (((hf A).differentiableOn (by simp)).differentiableAt (hs.mem_nhds hx)) v).differentiableAt

private lemma product_step (hs : IsOpen s) (hf : SmoothOn (n+1) s f)
    (hg : SmoothOn (n+1) s g) (o : Op k) (hx : x ∈ s) (A) :
    mixed [o] (fun y B => f y B * g y B) x A =
      f x A * mixed [o] g x A + mixed [o] f x A * g x (face o A) := by
  rcases o with ⟨i,_|d⟩
  · simp only [mixed,face,↓reduceIte]; ring
  simp only [mixed_dir]
  simp only [mixed,face,reduceCtorEq,↓reduceIte]
  rw [deriv_fun_mul (line_diff hs hf hx _ A) (line_diff hs hg hx _ A),zero_smul,add_zero,add_comm]

private lemma split_product (hs : IsOpen s) (q : List (Op k)) (o : Op k)
    (hf : SmoothOn (q.length+1) s f) (hg : SmoothOn (q.length+1) s g)
    (hx : x ∈ s) (A) :
    mixed (q++[o]) (fun y B => f y B * g y B) x A =
      mixed q (fun y B => f y B * mixed [o] g y B) x A +
      mixed q (fun y B => mixed [o] f y B * g y (face o B)) x A := by
  have df := hf.mixed hs [o] (m := q.length) le_rfl
  have dg := hg.mixed hs [o] (m := q.length) le_rfl
  have left : SmoothOn q.length s (fun y B => f y B * mixed [o] g y B) :=
    fun B => (hf.lower (Nat.le_succ _) B).mul (dg B)
  have right : SmoothOn q.length s (fun y B => mixed [o] f y B * g y (face o B)) :=
    fun B => (df B).mul (hg.lower (Nat.le_succ _) _)
  rw [append,← add hs left right q le_rfl hx A]
  exact congr_on hs (fun _ hy B => product_step hs hf hg o hy B) q hx A

-- With `keep = true`, separate the one term with no operation on f.
-- The branch that already hit f instead bounds the full product.
lemma product_bound (hs : IsOpen s) (hx : x ∈ s) (q : List (Op k)) (keep : Bool)
    (hf : SmoothOn q.length s f) (hg : SmoothOn q.length s g)
    {R : ℝ} (hr : 0 ≤ R)
    (b : ∀ a b, a.Sublist q → b.Sublist q → q.Perm (a ++ b) →
      (keep = true → a ≠ []) → ∀ B C, |mixed a f x B * mixed b g x C| ≤ R) (A) :
    |mixed q (fun y B => f y B * g y B) x A -
      (if keep then f x A * mixed q g x A else 0)| ≤ 2^q.length * R := by
  induction q using List.reverseRecOn generalizing f g keep A with
  | nil =>
    cases keep
    · simpa only [mixed,List.length_nil,pow_zero,one_mul,sub_zero,reduceCtorEq,↓reduceIte] using
        b [] [] (by simp) (by simp) (by simp) (by simp) A A
    simp [mixed,hr]
  | append_singleton q o ih =>
    simp only [List.length_append,List.length_singleton] at hf hg ⊢
    have sub : q.Sublist (q ++ [o]) := (List.prefix_append _ _).sublist
    have left := ih keep (hf.lower (Nat.le_succ _)) (hg.mixed hs [o] (m := q.length) le_rfl)
      (by
        intro a c ha hc perm hit B C
        rw [← append]
        exact b a (c++[o]) (ha.trans sub) (hc.append (List.Sublist.refl _))
          (by rw [← List.append_assoc]; exact perm.append_right _) hit B C) A
    have right := ih false (hf.mixed hs [o] (m := q.length) le_rfl)
      (g := fun y B => g y (face o B)) (fun B => hg.lower (Nat.le_succ _) _)
      (by
        intro a c ha hc perm _ B C
        rw [← append,on_face]
        apply b _ _ (ha.append (List.Sublist.refl _)) (hc.trans sub) _ (by simp) B _
        refine (perm.append_right [o]).trans ?_
        rw [List.append_assoc,List.append_assoc]
        exact List.perm_append_comm.append_left a) A
    simp only [reduceCtorEq,↓reduceIte,sub_zero] at right
    rw [split_product hs q o hf hg hx,append q [o] g,add_sub_right_comm,
      pow_succ,mul_two,add_mul]
    exact (abs_add_le _ _).trans (add_le_add left right)

end Orient.Evo.MixedExp
