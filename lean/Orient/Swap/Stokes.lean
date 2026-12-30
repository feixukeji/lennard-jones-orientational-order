import Orient.Swap.Polygon
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology

/-! Winding number comparison by summing the zero circulations on
triangular faces. Only the last two sides of a box need edge reversal. -/
noncomputable section
open Set LJ Orient.Concrete
open scoped Classical RealInnerProductSpace
namespace Orient.Swap

def turnAt (x y z : Plane) := (phase (y-x) (z-x)).arg

lemma angle_add {x y z u : Plane} (h : x ∉ convexHull ℝ {y,z,u}) :
    turnAt x y z + turnAt x z u = turnAt x y u := by
  let S := ({y,z,u} : Set Plane)
  let K := convexHull ℝ S
  have c := convex_convexHull ℝ S
  have fin : S.Finite := by unfold S; simp
  have comp : IsCompact K := fin.isCompact_convexHull ℝ
  have ne : K.Nonempty := ⟨y,subset_convexHull ℝ S (by simp [S])⟩
  obtain ⟨b,hb,e⟩ := exists_norm_eq_iInf_of_complete_convex ne comp.isComplete c x
  have hw : 0 < ‖b-x‖ := norm_sub_pos_iff.mpr (by rintro rfl; exact h hb)
  have pos (t) (ht : t ∈ S) : 0 < (phase (b-x) (t-x)).re := by
    have g := (norm_eq_iInf_iff_real_inner_le_zero c hb).mp e t (subset_convexHull ℝ S ht)
    have lt : 0 < ⟪b-x,t-x⟫ := by
      rw [show t-x = t-b+(b-x) by abel,inner_add_right,real_inner_self_eq_norm_sq]
      rw [← neg_sub b x,inner_neg_left] at g
      nlinarith
    simpa [PiLp.inner_apply,Fin.sum_univ_two,phase,mul_comm] using lt
  have a := pos y (by simp [S])
  have d := pos z (by simp [S])
  have f := pos u (by simp [S])
  unfold turnAt
  rw [phase_diff hw a d,phase_diff hw d f,phase_diff hw a f]
  ring

lemma turn_reverse {x y z : Plane} (h : x ∉ segment ℝ y z) :
    turnAt x z y = -turnAt x y z := by
  have g : x ∉ convexHull ℝ {y,z,y} := by
    simpa only [show ({y,z,y} : Set Plane) = {y,z} by ext; simp; tauto,convexHull_pair] using h
  have eq := angle_add g
  have z0 : turnAt x y y = 0 := by
    have e : phase (y-x) (y-x) = (((y-x) 0^2 + (y-x) 1^2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp only [phase,Complex.ofReal_re,Complex.ofReal_im,Local.cross] <;> ring
    rw [turnAt,e,Complex.arg_ofReal_of_nonneg (by positivity)]
  linarith

def side (n : ℕ) (s : Fin 4) (i : ℤ) : Lattice :=
  ![(i,-(n:ℤ)),((n:ℤ),i),(i+1,(n:ℤ)),(-(n:ℤ),i+1)] s

def axis (n : ℕ) := Finset.Ico (-(n:ℤ)) n
def cells (n : ℕ) := axis n ×ˢ axis n

lemma side_mem {n : ℕ} (_hn : 0 < n) (s : Fin 4) {i : ℤ} (hi : i ∈ axis n) :
    side n s i ∈ Concrete.boundary n := by
  rw [axis,Finset.mem_Ico] at hi
  rw [boundary_iff]
  fin_cases s <;> simp [rad,side] <;> omega

lemma side_next {n : ℕ} (hn : 0 < n) (s : Fin 4) {i : ℤ} (hi : i ∈ axis n) :
    Concrete.next (side n s i) =
      ![(i+1,-(n:ℤ)),((n:ℤ),i+1),(i,(n:ℤ)),(-(n:ℤ),i)] s := by
  rw [Concrete.next,boundary_iff.mp (side_mem hn s hi)]
  rw [axis,Finset.mem_Ico] at hi
  fin_cases s <;> simp [side] <;> split_ifs <;> simp [Prod.ext_iff] <;> omega

set_option maxHeartbeats 600000 in
lemma sum_sides {n : ℕ} (hn : 0 < n) (f : Lattice → ℝ) :
    ∑ v ∈ Concrete.boundary n, f v = ∑ s : Fin 4, ∑ i ∈ axis n, f (side n s i) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun i _ => side n i.1 i.2)
    (fun i hi => side_mem hn _ (Finset.mem_product.mp hi).2) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s,i⟩ hi ⟨t,j⟩ hj eq
    simp only [Finset.mem_product,axis,Finset.mem_Ico] at hi hj
    fin_cases s <;> fin_cases t <;> simp [side] at eq ⊢ <;> omega
  rintro ⟨x,y⟩ hv
  rw [boundary_iff,rad] at hv
  by_cases a : y = -(n:ℤ) ∧ x < n
  · exact ⟨(0,x),by simp [axis]; omega,by simp [side]; omega⟩
  by_cases b : x = n ∧ y < n
  · exact ⟨(1,y),by simp [axis]; omega,by simp [side]; omega⟩
  by_cases c : y = n ∧ -(n:ℤ) < x
  · exact ⟨(2,x-1),by simp [axis]; omega,by simp [side]; omega⟩
  exact ⟨(3,y-1),by simp [axis]; omega,by simp [side]; omega⟩

def curl (f : Lattice → Lattice → ℝ) (v : Lattice) :=
  let x := v+(1,0)
  let y := v+(0,1)
  let u := v+(1,1)
  (f v x - f y u) - (f v y - f x u)

lemma stokes {n : ℕ} (hn : 0 < n) (f : Lattice → Lattice → ℝ)
    (h : ∀ v ∈ Concrete.boundary n, f v (Concrete.next v) = -f (Concrete.next v) v) :
    ∑ v ∈ Concrete.boundary n, f v (Concrete.next v) = ∑ v ∈ cells n, curl f v := by
  let H := fun i j : ℤ => f (i,j) (i+1,j)
  let V := fun i j : ℤ => f (i,j) (i,j+1)
  have e (s : Fin 4) (i : ℤ) (hi : i ∈ axis n) :
      f (side n s i) (Concrete.next (side n s i)) =
      ![H i (-n),V n i,-H i n,-V (-n) i] s := by
    have a := h _ (side_mem hn s hi)
    rw [side_next hn s hi] at a ⊢
    fin_cases s
    · rfl
    · rfl
    · exact a
    exact a
  have a : (∑ v ∈ cells n, curl f v) =
      (∑ i ∈ axis n, (H i (-n)-H i n)) - ∑ j ∈ axis n, (V (-n) j-V n j) := by
    rw [cells,Finset.sum_product]
    have cc (i j : ℤ) : curl f (i,j) = (H i j-H i (j+1))-(V i j-V (i+1) j) := by
      simp [H,V,curl,Prod.mk_add_mk]
    simp_rw [cc]
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := axis n) (t := axis n) (f := fun i j => V i j),
      Finset.sum_comm (s := axis n) (t := axis n) (f := fun i j => V (i+1) j)]
    congr 1
    · rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_Ico_int_sub n (H i)
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_Ico_int_sub n (fun i => V i j)
  rw [a,sum_sides hn]
  have k (s : Fin 4) := Finset.sum_congr (s₁ := axis n) rfl (e s)
  simp_rw [k]
  simp [Fin.sum_univ_succ,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

end Orient.Swap
