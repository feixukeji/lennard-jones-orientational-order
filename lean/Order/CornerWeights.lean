import Order.Occupation
import Orient.Evo.Period

/-! Each ordered face carries three barycentric coefficients. Equal
vertices in two faces are combined before comparing the coefficients. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Faces

def corners (a b c : Plane) : Finset Plane := {a,b,c}

lemma corner_weights {a b c z : Plane} {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (sum : A+B < 1) (atPoint : z-a = A • (b-a)+B • (c-a))
    (S : Finset Plane) (sub : corners a b c ⊆ S) :
    ∃ f : Plane → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < f x ↔ x ∈ corners a b c) ∧
      ∑ x ∈ S, f x = 1 ∧ ∑ x ∈ S, f x • x = z := by
  let δ (p x : Plane) := if p = x then (1:ℝ) else 0
  have dpos (p x : Plane) : 0 ≤ δ p x := by unfold δ; split <;> norm_num
  have unit (p : Plane) (hp : p ∈ S) : ∑ x ∈ S, δ p x = 1 := by simp [δ,hp]
  have mean (p : Plane) (hp : p ∈ S) : ∑ x ∈ S, δ p x • x = p := by
    rw [sum_eq_single_of_mem p hp (fun x _ h => by simp [δ,Ne.symm h])]
    simp [δ]
  have sa := sub (show a ∈ corners a b c by simp [corners])
  have sb := sub (show b ∈ corners a b c by simp [corners])
  have sc := sub (show c ∈ corners a b c by simp [corners])
  have gap : 0 < 1-A-B := by linarith only [sum]
  let f (x) := (1-A-B)*δ a x + A*δ b x + B*δ c x
  have nn (x) : 0 ≤ f x := add_nonneg (add_nonneg (mul_nonneg gap.le (dpos _ _))
    (mul_nonneg ha.le (dpos _ _))) (mul_nonneg hb.le (dpos _ _))
  refine ⟨f,nn,fun x => ?_,?_,?_⟩
  · constructor
    · contrapose!
      simp only [corners,mem_insert,mem_singleton,not_or]
      rintro ⟨n,m,l⟩
      simp [f,δ,Ne.symm n,Ne.symm m,Ne.symm l]
    simp only [corners,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (by simpa [δ] using gap) (mul_nonneg ha.le (dpos _ _))) (mul_nonneg hb.le (dpos _ _))
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg gap.le (dpos _ _))
        (by simpa [δ] using ha)) (mul_nonneg hb.le (dpos _ _))
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg gap.le (dpos _ _))
      (mul_nonneg ha.le (dpos _ _))) (by simpa [δ] using hb)
  · simp only [f,sum_add_distrib,← mul_sum,unit _ sa,unit _ sb,unit _ sc]
    ring
  simp only [f,add_smul,mul_smul,sum_add_distrib,← smul_sum,mean _ sa,mean _ sb,mean _ sc]
  rw [sub_eq_iff_eq_add.mp atPoint]
  module

variable {l q : ℝ} {S : Config} {a b c : Plane}

lemma good_dist (hl : 0 < l) (hq : q ≤ 1/100) (ha : Good l q S.val a) (hb : b ∈ S.val)
    (edge : near l a b) : 99/100*l^2 ≤ ‖a-b‖^2 ∧ ‖a-b‖^2 ≤ 101/100*l^2 := by
  obtain ⟨_,v,_,_,full,good⟩ := ha
  obtain ⟨i,rfl⟩ := full _ hb edge
  have h := abs_le.mp ((show |‖v i-a‖^2/l^2-1| ≤ q from (good i).1).trans hq)
  rw [norm_sub_rev]
  exact ⟨(le_div_iff₀ (by positivity)).mp (by linarith only [h.1]),
    (div_le_iff₀ (by positivity)).mp (by linarith only [h.2])⟩

lemma good_lower (hl : 0 < l) (hq : q ≤ 1/100) (ha : Good l q S.val a)
    (hb : Good l q S.val b) (ne : a ≠ b) : 99/100*l^2 ≤ ‖a-b‖^2 := by
  by_cases short : ‖b-a‖ ≤ 13/10*l
  · exact (good_dist hl hq ha hb.1 ⟨ne.symm,short⟩).1
  rw [norm_sub_rev]
  exact le_trans (by linarith only [sq_nonneg l])
    (pow_le_pow_left₀ (by positivity) (le_of_not_ge short) 2)

lemma valid.corners_good (h : valid l q S a b c) (x) (hx : x ∈ corners a b c) :
    Good l q S.val x := by
  simp only [corners,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  exact h.2.2.1

lemma valid.corners_upper (h : valid l q S a b c) (hl : 0 < l) (hq : q ≤ 1/100)
    (x) (hx : x ∈ corners a b c) (y) (hy : y ∈ corners a b c) :
    ‖x-y‖^2 ≤ 101/100*l^2 := by
  obtain ⟨ga,gb,gc,ab,ac,bc⟩ := h
  have p := (good_dist hl hq ga gb.1 ab).2
  have r := (good_dist hl hq ga gc.1 ac).2
  have s := (good_dist hl hq gb gc.1 bc).2
  simp only [corners,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | assumption | rwa [norm_sub_rev] | rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]; positivity

lemma valid.translated {p : Period} {Y : Cloud}
    (h : valid l q (p.lift (points Y)) a b c) (u : Lattice) :
    valid l q (p.lift (points Y)) (a+p.shift u) (b+p.shift u) (c+p.shift u) := by
  have good (x) (g : Good l q (p.lift (points Y)).val x) :
      Good l q (p.lift (points Y)).val (x+p.shift u) := by
    simpa only [p.shift_neg,sub_neg_eq_add] using periodic_good g (-u)
  obtain ⟨ga,gb,gc,ab,ac,bc⟩ := h
  exact ⟨good _ ga,good _ gb,good _ gc,by simpa [near] using ab,
    by simpa [near] using ac,by simpa [near] using bc⟩

end Orient.Faces
