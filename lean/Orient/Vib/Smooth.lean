import Orient.Vib.Site

/-! Regularity on finite root lists. Integrating a polynomial in the rank
can be done recursively, keeping all its moments as functions of the offsets.
In particular this step does not require a domination hypothesis on U away
from separated configurations. -/
noncomputable section
open LJ hiding phi
open MeasureTheory hiding average
open Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib

lemma step_eq : step01 = Real.smoothTransition := by
  have h : stepFn = expNegInvGlue := by
    funext t
    simp only [stepFn,expNegInvGlue,neg_div,one_div]
    split_ifs <;> first | rfl | linarith
  funext x
  rw [step01,h]; rfl

lemma fall_smooth (a b : ℝ) : ContDiff ℝ 6 (fall a b) := by
  unfold fall
  rw [step_eq]
  exact (Real.smoothTransition.contDiff (n := 6)).comp
    ((contDiff_const.sub contDiff_id).div_const _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {ι : Type}

def moment (I : Finset ι) (p : E → ι → ℝ) (f : E → Finset ι → ℝ) (n : ℕ) (x : E) :=
  ∫ t in Set.Icc (0:ℝ) 1, t^n * average I (fun i => t*p x i) (f x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma moment_add (I : Finset ι) {i : ι} (hi : i ∉ I) (p : E → ι → ℝ)
    (f : E → Finset ι → ℝ) (n : ℕ) (x : E) :
    moment (insert i I) p f n x = moment I p f n x + p x i *
      (moment I p (fun y S => f y (insert i S)) (n+1) x - moment I p f (n+1) x) := by
  let a := fun (k : ℕ) (g : Finset ι → ℝ) (t : ℝ) =>
    t^k * average I (fun j => t*p x j) g
  have c (k g) : IntegrableOn (a k g) (Set.Icc (0:ℝ) 1) :=
    ((continuous_id.pow k).mul (average_cont _ _
      (p := fun t j => t*p x j) (fun _ => continuous_id.mul continuous_const))).integrableOn_Icc
  let g := fun S => f x (insert i S)
  have w := integral_add (c n (f x)) (((c (n+1) g).sub (c (n+1) (f x))).const_mul (p x i))
  refine Eq.trans ?_ (w.trans ?_)
  · unfold moment
    congr 1
    funext t
    simp only [a,average_insert hi,pow_succ,g,Pi.sub_apply]
    ring
  simp only [Pi.sub_apply]
  rw [integral_const_mul, integral_sub (c _ _) (c _ _)]
  rfl

lemma moment_smooth {p : E → ι → ℝ} {I : Finset ι} {f : E → Finset ι → ℝ}
    (hp : ∀ i ∈ I, ContDiffAt ℝ 6 (fun y => p y i) x)
    (hf : ∀ S ⊆ I, ContDiffAt ℝ 6 (fun y => f y S) x) (n : ℕ) :
    ContDiffAt ℝ 6 (moment I p f n) x := by
  induction I using Finset.induction_on generalizing n f with
  | empty =>
    have e : moment ∅ p f n = fun y =>
        (∫ t in Set.Icc (0:ℝ) 1, t^n)*f y ∅ := by
      funext y; simp only [moment,average_empty,integral_mul_const]
    rw [e]
    exact contDiffAt_const.mul (hf _ (by simp))
  | @insert i I hi ih =>
    have q := fun j hj => hp j (mem_insert_of_mem (s := I) hj)
    have a (k) := ih (f := f) q (fun S hS => hf S (hS.trans (subset_insert _ _))) k
    have b := ih (f := fun y S => f y (insert i S)) q
      (fun S hS => hf _ (insert_subset_insert _ hS)) (n+1)
    rw [show moment (insert i I) p f n = _ from funext (moment_add I hi p f n)]
    exact (a n).add ((hp _ (mem_insert_self _ _)).mul (b.sub (a _)))

variable {η L : ℝ} {U : Correction} {z : E → Patch}

lemma listed_smooth (h : Regular η L U) {S : Finset Lattice}
    (sep : Apart η (z x) S) (smooth : ∀ i ∈ S, ContDiffAt ℝ 6 (fun y => z y i) x) :
    ContDiffAt ℝ 6 (fun y => listed U (z y) S) x := by
  let e := S.equivFin.symm
  let X := fun y (i : Fin S.card) => z y (e i)
  have w := h.2.2 none (by simp) S.card (X x) (fun _ => ∅)
    (fun i j ne => sep _ (e i).property _ (e j).property
      (fun eq => ne (e.injective (Subtype.ext eq))))
  let f := fun y : Fin S.card → Plane => sector none U (fun _ => ∅) y univ
  have d : ContDiffAt ℝ 6 f (X x) := w
  have u : ContDiffAt ℝ 6 X x := contDiffAt_pi.mpr fun i => smooth _ (e i).property
  have a : univ.image (fun i => (e i).val) = S := by
    ext v
    rw [mem_image]
    exact ⟨fun ⟨i,_,eq⟩ => eq ▸ (e i).property,
      fun hv => ⟨e.symm ⟨v,hv⟩,mem_univ _,by simp⟩⟩
  convert d.comp x u using 1
  funext y
  unfold listed
  conv_lhs => rw [← a,image_image]
  rfl

lemma insertion_smooth (h : Regular η L U) (he : 0 ≤ η) (hz : ∀ y, z y 0 = 0)
    {V : Finset Lattice} (hv : 0 ∉ V) (sep : Apart η (z x) (insert 0 V))
    (smooth : ∀ i, ContDiffAt ℝ 6 (fun y => z y i) x) (t : ℝ) :
    ContDiffAt ℝ 6 (fun y => insertion U V t (z y)) x := by
  let p := fun y i => fall (t/2) t ‖z y i‖
  have e : (fun y => insertion U V t (z y)) =
      moment V p (fun y => rootDiff U (z y)) 0 := by
    funext y
    simp only [moment,pow_zero,one_mul,insertion_eq,integrand,p]
  rw [e]
  apply moment_smooth
  · intro i hi
    have w := sep i (mem_insert_of_mem hi) 0 (mem_insert_self _ _) (ne_of_mem_of_not_mem hi hv)
    rw [hz,sub_zero] at w
    exact (fall_smooth _ _).contDiffAt.comp x
      ((smooth i).norm ℝ (norm_pos_iff.mp (he.trans_lt w)))
  intro S hS
  have a (T : Finset Lattice) (ht : T ⊆ insert 0 V) :=
    listed_smooth h (S := T) (x := x) (z := z)
      (fun i hi j hj => sep i (ht hi) j (ht hj)) (fun i _ => smooth i)
  simp_rw [rootDiff_eq (hz _)]
  exact (a _ (insert_subset_insert _ hS)).sub (a S (hS.trans (subset_insert _ _)))

theorem phi_smooth (h : Regular η L U) (he : 0 ≤ η) (hz : ∀ y, z y 0 = 0)
    {V : Finset Lattice} (hv : 0 ∉ V) (sep : Apart η (z x) (insert 0 V))
    (smooth : ∀ i, ContDiffAt ℝ 6 (fun y => z y i) x) (k : ℕ) :
    ContDiffAt ℝ 6 (fun y => phi U V k (z y)) x := by
  have d := insertion_smooth h he hz hv sep smooth
  unfold phi
  by_cases hk : k = 0
  · simp only [hk,↓reduceIte,sub_zero]; exact d _
  simp only [hk,↓reduceIte]
  exact (d _).sub (d _)

end Orient.Vib
