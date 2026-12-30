import Orient.Design.Energy

noncomputable section
open Set
open scoped Classical
namespace Orient.Evo.Low
open Concrete

variable {ι κ : Type} {I J : Finset ι} {i : ι}

def prob (p : ι → ℝ) (I A : Finset ι) := ∏ j ∈ I, if j ∈ A then p j else 1-p j

lemma prob_insert (p : ι → ℝ) (A : Finset ι) (hi : i ∉ I) :
    prob p I (insert i A) = prob p I A := by
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [show j ≠ i from ne_of_mem_of_not_mem hj hi]

lemma avg_insert (f : Finset ι → ℝ) (p : ι → ℝ) (hi : i ∉ I) :
    average (insert i I) p f =
      (1-p i) * average I p f + p i * average I p (fun A => f (insert i A)) := by
  unfold average
  rw [Finset.sum_powerset_insert hi,Finset.mul_sum,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.prod_insert hi,ite_eq_right (fun h => hi (Finset.mem_powerset.mp hA h)),mul_assoc]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_insert hi,ite_eq_left (Finset.mem_insert_self i A),mul_assoc]
  exact congrArg (p i * ·) (congrArg (· * f (insert i A)) (prob_insert p A hi))

lemma avg_const (I : Finset ι) (p : ι → ℝ) (b : ℝ) :
    average I p (fun _ => b) = b := by
  induction I using Finset.induction_on with
  | empty => simp [average]
  | @insert i I hi ih => rw [avg_insert _ _ hi,ih]; ring

lemma avg_dist {p : ι → ℝ} (hp : ∀ i ∈ I, p i ∈ Icc (0:ℝ) 1)
    {f g : Finset ι → ℝ} {b : ℝ} (h : ∀ A ⊆ I, |f A - g A| ≤ b) :
    |average I p f - average I p g| ≤ b := by
  refine le_trans ?_ (avg_const I p b).le
  unfold average
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A hA => ?_)
  have d : 0 ≤ prob p I A :=
    Finset.prod_nonneg fun i hi => by split; exact (hp _ hi).1; exact sub_nonneg.mpr (hp _ hi).2
  unfold prob at d
  rw [← mul_sub,abs_mul,abs_of_nonneg d]
  exact mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.mp hA)) d

lemma avg_match (I : Finset ι) {p q : ι → ℝ} (h : ∀ i ∈ I, p i = q i)
    (f : Finset ι → ℝ) : average I p f = average I q f := by
  refine Finset.sum_congr rfl fun A _ => congrArg (· * f A)
    (Finset.prod_congr rfl fun i hi => ?_)
  rw [h i hi]

lemma avg_trim (sub : J ⊆ I) (p : ι → ℝ) (f : Finset ι → ℝ)
    (h : ∀ i ∈ I, i ∉ J → p i = 0) : average I p f = average J p f := by
  have e (T : Finset ι) (d : ∀ i ∈ T, p i = 0) :
      average (T ∪ J) p f = average J p f := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T _ ih =>
      rw [Finset.insert_union]
      have t := ih (fun j hj => d _ (Finset.mem_insert_of_mem hj))
      by_cases q : i ∈ T ∪ J
      · rwa [Finset.insert_eq_of_mem q]
      rw [avg_insert _ _ q,d i (Finset.mem_insert_self _ _),zero_mul,sub_zero,one_mul,add_zero,t]
  simpa only [Finset.sdiff_union_of_subset sub] using e (I \ J)
    (fun i hi => h i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)

lemma avg_image (e : ι → κ) (he : InjOn e ↑I) (p : κ → ℝ) (f : Finset κ → ℝ) :
    average (I.image e) p f = average I (p ∘ e) (fun A => f (A.image e)) := by
  have inj : InjOn (Finset.image e) ↑I.powerset := by
    intro A hA B hB eq
    ext x
    have dir (A B : Finset ι) (a : A ⊆ I) (b : B ⊆ I) (d : A.image e = B.image e)
        (hx : x ∈ A) : x ∈ B := by
      have t := Finset.mem_image_of_mem e hx
      rw [d] at t
      obtain ⟨y,hy,u⟩ := Finset.mem_image.mp t
      exact he (b hy) (a hx) u ▸ hy
    exact ⟨dir A B (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) eq,
      dir B A (Finset.mem_powerset.mp hB) (Finset.mem_powerset.mp hA) eq.symm⟩
  unfold average
  rw [Finset.powerset_image,Finset.sum_image inj]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_image he]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
  have t : e j ∈ A.image e ↔ j ∈ A := by
    refine ⟨fun h => ?_,Finset.mem_image_of_mem e⟩
    obtain ⟨i,hi,d⟩ := Finset.mem_image.mp h
    exact he (Finset.mem_powerset.mp hA hi) hj d ▸ hi
  simp only [t,Function.comp_apply]

lemma avg_change {p q : ι → ℝ} {f : Finset ι → ℝ} {B : ι → ℝ}
    (hp : ∀ i ∈ I, p i ∈ Icc (0:ℝ) 1) (hq : ∀ i ∈ I, q i ∈ Icc (0:ℝ) 1)
    (h : ∀ i ∈ I, ∀ A ⊆ I.erase i, |f (insert i A)-f A| ≤ B i) :
    |average I p f - average I q f| ≤ ∑ i ∈ I, |p i-q i| * B i := by
  have move (T : Finset ι) (sub : T ⊆ I) :
      |average I (fun i => if i ∈ T then p i else q i) f - average I q f| ≤
        ∑ i ∈ T, |p i-q i| * B i := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      let r := fun i => if i ∈ T then p i else q i
      let s := fun j => if j ∈ insert i T then p j else q j
      have m := sub (Finset.mem_insert_self i T)
      have h₁ (j) (hj : j ∈ I.erase i) : s j = r j := by
        simp [s,r,(Finset.mem_erase.mp hj).1]
      have e : average I s f - average I r f = (p i-q i) *
          (average (I.erase i) r (fun A => f (insert i A)) - average (I.erase i) r f) := by
        conv_lhs =>
          rw [← Finset.insert_erase m,avg_insert _ _ (Finset.notMem_erase _ _),
            avg_insert _ _ (Finset.notMem_erase _ _),avg_match _ h₁,avg_match _ h₁,
            show s i = p i by simp [s],show r i = q i by simp [r,hi]]
        ring
      have a (j) (hj : j ∈ I.erase i) : r j ∈ Icc (0:ℝ) 1 := by
        unfold r
        split
        · exact hp j (Finset.mem_erase.mp hj).2
        exact hq j (Finset.mem_erase.mp hj).2
      rw [Finset.sum_insert hi]
      refine (abs_sub_le _ (average I r f) _).trans (add_le_add ?_
        (ih fun j hj => sub (Finset.mem_insert_of_mem hj)))
      rw [e,abs_mul]
      exact mul_le_mul_of_nonneg_left (avg_dist a (h i m)) (abs_nonneg _)
  have d := move I (Finset.Subset.refl _)
  rwa [avg_match I (q := p) (fun i hi => ite_eq_left hi)] at d

end Orient.Evo.Low
