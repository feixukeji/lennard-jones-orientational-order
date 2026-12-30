import SunHu.Descent

/-! Transporting a direction around the finite quotient of a clean
period. A vertex may carry several orientations in the same orbit. -/
open LJ LJ.Local Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Rigid

structure Atlas (ι : Type*) (l : ℝ) where
  pos : 0 < l
  S : ι → Finset Plane
  q : ι → ℝ
  r : ∀ i, Rosette l (q i) (S i)
  go : ι → Plane → ι
  back : ∀ i, ∀ x ∈ S i, -x ∈ S (go i x) ∧ go (go i x) (-x) = i
  tri : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, y ≠ x → ‖y-x‖ ≤ 1.3*l →
    y-x ∈ S (go i x) ∧ go (go i x) (y-x) = go i y
  connected : ∀ P : ι → Prop, (∃ i, P i) →
    (∀ i, P i → ∀ x ∈ S i, P (go i x)) → ∀ i, P i

abbrev State (ι : Type*) := ι × Fin 6

namespace Atlas
variable {ι : Type*} {l : ℝ} (g : Atlas ι l)

def edge (i : State ι) (k : Fin 6) := (g.r i.1).v (i.2+k)
theorem belongs (i : State ι) (k) : g.edge i k ∈ g.S i.1 := (g.r i.1).mem _
theorem size (i : State ι) (k) :
    0.98*l ≤ ‖g.edge i k‖ ∧ ‖g.edge i k‖ ≤ 1.02*l := (g.r i.1).sizes _
theorem unique (i : State ι) : Function.Injective (g.edge i) :=
  fun _ _ e => add_left_cancel ((g.r i.1).injective e)
theorem all (i : State ι) {x} (a : x ∈ g.S i.1) : ∃ k, g.edge i k = x := by
  obtain ⟨k,e⟩ := (g.r i.1).cover x a
  exact ⟨k-i.2,by rw [edge,add_sub_cancel];exact e⟩
theorem close (i : State ι) (k) :
    ‖g.edge i k - turn k (g.edge i 0)‖ ≤ 10*g.q i.1*l := by
  rw [edge,edge,add_zero]
  exact (g.r i.1).close _ _
theorem approx (i : State ι) (k) :
    ‖g.edge i k - turn k (g.edge i 0)‖ ≤ 0.01*l :=
  (g.close i k).trans (by linarith [mul_le_mul_of_nonneg_right (g.r i.1).small g.pos.le])

theorem exists_next (i : State ι) (k : Fin 6) : ∃ j : State ι,
    j.1 = g.go i.1 (g.edge i k) ∧ g.edge j (k+3) = -g.edge i k := by
  obtain ⟨v,h⟩ := (g.r _).cover _ (g.back i.1 _ (g.belongs i k)).1
  exact ⟨⟨_,v-(k+3)⟩,rfl,by simpa only [edge,sub_add_cancel] using h⟩

def step (k : Fin 6) (i : State ι) := (g.exists_next i k).choose
theorem step_base (k) (i) : (g.step k i).1 = g.go i.1 (g.edge i k) :=
  (g.exists_next i k).choose_spec.1
theorem step_edge (k) (i) : g.edge (g.step k i) (k+3) = -g.edge i k :=
  (g.exists_next i k).choose_spec.2

theorem identify {i j : State ι} (e : i.1 = j.1) (k : Fin 6)
    (v : g.edge i k = g.edge j k) : i = j := by
  apply Prod.ext e
  unfold edge at v
  rw [e] at v
  exact add_right_cancel ((g.r _).injective v)

theorem step_back (k : Fin 6) (i : State ι) : g.step (k+3) (g.step k i) = i := by
  apply g.identify _ (k+3+3)
  · rw [g.step_edge,g.step_edge,neg_neg,show k+3+3=k by omega]
  · rw [g.step_base,g.step_edge,g.step_base]
    exact (g.back _ _ (g.belongs i k)).2

theorem injective (k : Fin 6) : Function.Injective (g.step k) :=
  Function.LeftInverse.injective (g:=g.step (k+3)) (g.step_back _)

theorem transport (i : State ι) (k : Fin 6) :
    ‖g.edge (g.step k i) 0 - g.edge i 0‖ ≤ 0.02*l := by
  have a := g.approx (g.step k i) (k+3)
  rw [g.step_edge,turn_opp,neg_sub_neg] at a
  rw [←turn_norm k,turn_sub,norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g.edge i k) _).trans
  rw [norm_sub_rev _ (g.edge i k)]
  rw [norm_sub_rev] at a
  linarith [g.approx i k]

theorem near_state {i j : State ι} (a : i.1 = j.1)
    (e : ‖g.edge i 0 - g.edge j 0‖ < 0.9*l) : i = j := by
  have t := g.belongs i 0
  rw [a] at t
  exact g.identify a 0 ((g.r j.1).sep _ t _ (g.belongs j 0) e)

end Atlas
end SunHu.Rigid

