import SunHu.DefStrain

/-! A point of the Voronoi cell of a good vertex belongs to the
closed fan of its six nearest-neighbour triangles. Positivity of the
six consecutive determinants gives a covering by sectors. -/
open LJ LJ.Local Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex

def dot (x y : Plane) := x 0*y 0+x 1*y 1

theorem oriented (u v x : Plane) :
    cross u x*dot v x - cross v x*dot u x = cross u v*‖x‖^2 := by
  rw [norm_sq_coord]
  unfold cross dot
  ring

theorem advancing (u v x : Plane) (b : 0 < cross u v) (ne : x ≠ 0)
    (s : 0 < cross u x*cross v x) :
    dot u x/cross u x < dot v x/cross v x := by
  have a : cross u x ≠ 0 := left_ne_zero_of_mul s.ne'
  have c : cross v x ≠ 0 := right_ne_zero_of_mul s.ne'
  have t := mul_pos b (sq_pos_of_pos (norm_pos_iff.mpr ne))
  rw [←oriented] at t
  apply lt_of_mul_lt_mul_right _ s.le
  rw [show dot u x/cross u x*(cross u x*cross v x) = dot u x*cross v x by field_simp,
      show dot v x/cross v x*(cross u x*cross v x) = dot v x*cross u x by field_simp]
  linarith

open Fin.NatCast in
theorem sector (u : Fin 6 → Plane) (b : ∀ i, 0 < cross (u i) (u (i+1))) (x : Plane) :
    ∃ i, 0 ≤ cross (u i) x ∧ cross (u (i+1)) x ≤ 0 := by
  by_cases ne : x = 0
  · exact ⟨0,by simp [ne,cross],by simp [ne,cross]⟩
  by_contra! h
  have same (i : Fin 6) : 0 < cross (u i) x*cross (u (i+1)) x := by
    by_cases p : ∃ m, 0 ≤ cross (u m) x
    · obtain ⟨m,a⟩ := p
      have pos (v : Fin 6) : 0 < cross (u v) x := by
        have step (n : ℕ) : 0 < cross (u (m+(n:Fin 6)+1)) x := by
          induction n with
          | zero => simpa using h m a
          | succ n ih =>
            rw [Nat.cast_succ,←add_assoc m]
            exact h _ ih.le
        have eq : m+(↑(v-m-1).val:Fin 6)+1 = v := by
          rw [Fin.cast_val_eq_self]
          abel
        rw [←eq]
        exact step _
      exact mul_pos (pos i) (pos _)
    push Not at p
    exact mul_pos_of_neg_of_neg (p i) (p _)
  obtain ⟨i,_,k⟩ := exists_max_image univ (fun j => dot (u j) x / cross (u j) x)
    univ_nonempty
  exact not_lt.mpr (k (i+1) (mem_univ _)) (advancing _ _ _ (b i) ne (same i))


def Triangle (v w x : Plane) :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧ x = A • v + B • w

theorem expand (v w x : Plane) (b : 0 < cross v w) :
    x = (-cross w x/cross v w) • v + (cross v x/cross v w) • w := by
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  fin_cases i <;> unfold cross <;> simp <;> ring

theorem dot_norm (v x : Plane) :
    ‖x-v‖^2 = ‖x‖^2 + ‖v‖^2-2*dot x v := by
  simp only [norm_sq_coord,dot,PiLp.sub_apply]; ring

theorem dot_v (v w : Plane) {θ : ℝ} (t : θ ≤ 1/50)
    (h : |‖v‖^2-1| ≤ θ) (k : |‖w‖^2-1| ≤ θ) (d : |‖w-v‖^2-1| ≤ θ) :
    11/10 ≤ dot v v + dot v w := by
  rw [dot_norm] at d
  have a : dot w v = dot v w := by unfold dot;ring
  have c : dot v v = ‖v‖^2 := by rw [norm_sq_coord,dot];ring
  linarith [abs_le.mp h,abs_le.mp k,abs_le.mp d]

theorem in_triangle (v w x : Plane) (b : 0 < cross v w)
    (u : 0 ≤ cross v x) (z : cross w x ≤ 0) {θ : ℝ} (t : θ ≤ 1/50)
    (h : |‖v‖^2-1| ≤ θ) (k : |‖w‖^2-1| ≤ θ) (d : |‖w-v‖^2-1| ≤ θ)
    (p : ‖x‖ ≤ ‖x-v‖) (q : ‖x‖ ≤ ‖x-w‖) : Triangle v w x := by
  let A := -cross w x/cross v w
  let B := cross v x/cross v w
  have a : 0 ≤ A := div_nonneg (neg_nonneg.mpr z) b.le
  have c : 0 ≤ B := div_nonneg u b.le
  have e : x = A • v+B • w := expand v w x b
  refine ⟨A,B,a,c,?_,e⟩
  have s := pow_le_pow_left₀ (norm_nonneg _) p 2
  have r := pow_le_pow_left₀ (norm_nonneg _) q 2
  rw [dot_norm] at s r
  have upper : dot x v+dot x w ≤ 1+θ := by linarith [abs_le.mp h,abs_le.mp k]
  have lower :
      dot x v + dot x w = A*(dot v v + dot v w)+B*(dot w w + dot w v) := by
    rw [e]
    simp only [dot,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  have u₁ := dot_v v w t h k d
  have u₂ := dot_v w v t k h (by rw [norm_sub_rev];exact d)
  linarith [mul_le_mul_of_nonneg_left u₁ a,mul_le_mul_of_nonneg_left u₂ c]

end SunHu.Defect.Hex
