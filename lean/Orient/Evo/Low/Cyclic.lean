import Orient.Evo.Low.Spokes
import Orient.Evo.Attempt

noncomputable section
open Set LJ LJ.Local
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

lemma flat {a b x : ℝ} (h : a < b) (t : x ≤ a) : fall a b x = 1 :=
  step_one ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

lemma up {a b x : ℝ} (h : a < b) (t : b ≤ x) : rise a b x = 1 :=
  step_one ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

lemma cutoff_short {l a b : ℝ} {x : Plane} (hl : 0 < l) (h : a < b) (u : b ≤ 1/10)
    (ne : fall a b (err l x) ≠ 0) : ‖x‖ < 1.4*l := by
  have t : err l x < b := by
    by_contra! bad
    have z := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (sub_nonneg.mpr h.le)
    simp [fall,step01,stepFn,not_lt.mpr z] at ne
  have d := (div_lt_iff₀ (sq_pos_of_pos hl)).mp (sub_lt_iff_lt_add.mp (abs_lt.mp t).2)
  nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg l),sq_pos_of_pos hl]

lemma rise_pos {x : ℝ} (ne : rise (1/2) (3/4) x ≠ 0) : 0 < x := by
  by_contra! z
  have t : (x-1/2)/(3/4-1/2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  exact ne (by rw [rise,step01,stepFn,ite_eq_right (not_lt.mpr t),zero_div])

lemma adj_direction (i j k : Fin 6) (h : eu j-eu i = eu k) :
    j = i+1 ∨ i = j+1 := by revert i j k; decide

def spokes (X : Patch) (v : Lattice) (i : Fin 6) (k : Fin 6) := X (v+eu (i+k))

variable {X : Patch} {l θ τ a b : ℝ}
namespace RegularNet
variable (s : RegularNet X l θ τ)
include s

lemma spokes_inj (v : Lattice) (i : Fin 6) : Function.Injective (spokes X v i) :=
  fun _ _ e => add_left_cancel (eu_inj (add_left_cancel (s.injective e)))

lemma spokes_ne (v : Lattice) (i k : Fin 6) : spokes X v i k ≠ X v :=
  fun e => eu_ne _ (add_left_cancel ((s.injective e).trans (add_zero _).symm))

lemma canonical (v : Lattice) (i : Fin 6) (ha : τ/4 ≤ a) (hab : a < b) :
    star (range X) l a b 1.31 (X v) (spokes X v i) = 1 := by
  unfold Concrete.star
  rw [Finset.prod_eq_one (fun k _ => ?_),one_mul]
  · refine (tprod_congr (g := fun _ => (1:ℝ)) ?_).trans tprod_one
    rintro ⟨y,hy⟩
    split
    · rfl
    rename_i d
    obtain ⟨w,rfl⟩ := hy
    refine up (by norm_num) ((le_div_iff₀ s.length).mpr ?_)
    have t : w ≠ v := fun e => d (Or.inl (congrArg X e))
    have g : ∀ j, w ≠ v+eu j := by
      rintro j rfl
      exact d (Or.inr ⟨j-i,by simp [spokes]⟩)
    exact le_trans (by linarith [s.length] : 1.34*l ≤ 1.4*l) (s.far t g)
  unfold spokes
  rw [← add_assoc i k 1,flat hab ((s.length_err (k := i+k) (by rw [add_sub_cancel_left])).trans ha),
    flat hab ((s.length_err (k := i+k+2) (by rw [add_sub_add_left_eq_sub,eu_step])).trans ha),
    up (by norm_num) (s.cross v (i+k)),one_mul,one_mul]

lemma cyclic (v : Lattice) {y : Fin 6 → Plane} (inj : Function.Injective y)
    (mem : ∀ k, y k ∈ range X ∧ y k ≠ X v) (ha : a < b) (hb : b ≤ 1/10) {gap : ℝ}
    (pos : star (range X) l a b gap (X v) y ≠ 0) :
    ∃ i, y = spokes X v i := by
  have nz (k : Fin 6) :
      fall a b (err l (y k-X v)) * fall a b (err l (y (k+1)-y k)) *
      rise (1/2) (3/4) (Local.cross (y k-X v) (y (k+1)-X v)/l^2) ≠ 0 :=
    fun z => pos (by rw [Concrete.star,Finset.prod_eq_zero (Finset.mem_univ k) z,zero_mul])
  have d (k : Fin 6) : ∃ i, y k = X (v+eu i) := by
    obtain ⟨⟨w,e⟩,ne⟩ := mem k
    have t := cutoff_short s.length ha hb (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (nz k)).1).1
    rw [← e] at t ne
    exact (s.short (fun a => ne (congrArg X a)) t).imp fun i he => e.symm.trans (congrArg X he)
  choose u hu using d
  have step (k : Fin 6) : u (k+1) = u k + 1 := by
    obtain ⟨left,right⟩ := mul_ne_zero_iff.mp (nz k)
    have t := cutoff_short s.length ha hb (mul_ne_zero_iff.mp left).2
    have q := rise_pos right
    rw [hu,hu] at t q
    have ne : v+eu (u (k+1)) ≠ v+eu (u k) := by
      intro he
      have e := inj ((hu (k+1)).trans ((congrArg X he).trans (hu k).symm))
      exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))
    obtain ⟨i,hi⟩ := s.short ne t
    rw [add_assoc,add_right_inj,add_comm (eu (u k)),← sub_eq_iff_eq_add] at hi
    rcases adj_direction _ _ i hi with e|e
    · exact e
    have c := s.cross v (u (k+1))
    rw [← e] at c
    have w (x y : Plane) : Local.cross x y = -Local.cross y x := by unfold Local.cross; ring
    rw [w,neg_div] at q
    linarith
  refine ⟨u 0,funext fun k => (hu k).trans ?_⟩
  have t : u k = u 0 + k := by
    have t1 : u 1 = u 0 + 1 := step 0
    have t2 : u 2 = u 1 + 1 := step 1
    have t3 : u 3 = u 2 + 1 := step 2
    have t4 : u 4 = u 3 + 1 := step 3
    have t5 : u 5 = u 4 + 1 := step 4
    fin_cases k <;> norm_num <;> simp [t1,t2,t3,t4,t5,add_assoc]
  rw [t]
  rfl

end RegularNet
end Orient.Evo.Low
