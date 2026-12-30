import SunHu.NullArea

/-! The two neighbours of each spoke. This uses only the Borel
star test, circular order, and separation at the neighbouring centres. -/
open LJ LJ.Local Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Rigid

variable {l q : ℝ} {s : Finset Plane} {u v : Plane}
theorem arc_swap (a b c : ℝ) : inArc a b c ↔ inArc b c a := by
  unfold inArc
  grind

theorem ray_mem (v : Plane) : ray v ∈ Set.Ioc (-π) π := Complex.arg_mem_Ioc _

theorem neighbours (h : regular l q s) (m : u ∈ s) :
    ∃ v ∈ s, ∃ w ∈ s, v ≠ w ∧ lengthOK l q (v-u) ∧ lengthOK l q (w-u) := by
  let t := s.erase u
  have c : s.card = 6 := by exact_mod_cast h.1
  have n : 1 < t.card := by unfold t; rw [card_erase_of_mem m,c];decide
  let f (x) := arc (ray u) (ray x)
  have diff (x) (e : x ∈ t) := mem_erase.mp e
  have dir (x) (e : x ∈ t) : ray u ≠ ray x :=
    (((h.2 u m).2 x (diff x e).2).resolve_left (diff x e).1.symm).1
  obtain ⟨v,a,k⟩ := t.exists_min_image f (card_pos.mp (by omega))
  obtain ⟨w,b,g⟩ := t.exists_max_image f (card_pos.mp (by omega))
  refine ⟨v,(diff v a).2,w,(diff w b).2,?_,?_,?_⟩
  · intro e
    obtain ⟨z,d,j⟩ := exists_mem_ne n v
    have r : f v = f z := le_antisymm (k z d) (by rw [e]; exact g z d)
    have r' : ray v = ray z := by
      have t := dir v a
      have t' := dir z d
      have i := ray_mem z
      have i' := ray_mem v
      unfold f arc at r
      obtain ⟨_,_⟩ := i
      obtain ⟨_,_⟩ := i'
      split_ifs at r <;> linarith
    exact (((h.2 z (diff _ d).2).2 v (diff _ a).2).resolve_left j).1 r'.symm
  · apply (((h.2 _ m).2 _ (diff _ a).2).resolve_left (diff _ a).1.symm).2
    intro z hz r
    have e : z ≠ u := by intro e; subst z; unfold inArc at r; grind
    exact (not_lt_of_ge (k z (mem_erase.mpr ⟨e,hz⟩)))
      ((arc_character (ray_mem u) (ray_mem v) (ray_mem z)).mp r).2
  · unfold lengthOK
    rw [norm_sub_rev]
    apply (((h.2 _ (diff _ b).2).2 _ m).resolve_left (diff _ b).1).2
    intro z hz r
    have e : z ≠ u := by intro e; subst z; unfold inArc at r; grind
    rw [arc_swap] at r
    exact (not_lt_of_ge (g z (mem_erase.mpr ⟨e,hz⟩)))
      ((arc_character (ray_mem u) (ray_mem z) (ray_mem w)).mp r).2

theorem squared (p : 0 < l) (h : lengthOK l q v) :
    |‖v‖^2-l^2| ≤ q*l^2 := by
  rw [←div_le_iff₀ (sq_pos_of_pos p),←abs_of_pos (sq_pos_of_pos p),←abs_div,
    abs_of_pos (sq_pos_of_pos p),sub_div,div_self (sq_pos_of_pos p).ne']
  exact h

theorem length_range (p : 0 < l) (b : q ≤ 1/50) (h : lengthOK l q v) :
    0.98*l ≤ ‖v‖ ∧ ‖v‖ ≤ 1.02*l := by
  have a := abs_le.mp (squared p h)
  have e := mul_le_mul_of_nonneg_right b (sq_nonneg l)
  constructor <;> nlinarith [norm_nonneg v]

theorem nonflat (p : 0 < l) (b : q ≤ 1/50) (i : lengthOK l q u)
    (j : lengthOK l q v) (k : lengthOK l q (v-u)) : cross u v ≠ 0 := by
  have h := abs_le.mp (squared p i)
  have a := abs_le.mp (squared p j)
  have d := abs_le.mp (squared p k)
  rw [norm_sub_sq_real,real_inner_comm] at d
  have e := mul_le_mul_of_nonneg_right b (sq_nonneg l)
  have lo : 0 < inner ℝ u v := by nlinarith
  have z : inner ℝ u v < ‖u‖ * ‖v‖ := by
    nlinarith [mul_le_mul (length_range p b i).1 (length_range p b j).1 (by positivity)
      (norm_nonneg u)]
  intro zero
  have r := cross_sq u v
  rw [zero,←mul_pow] at r
  nlinarith

end SunHu.Rigid

