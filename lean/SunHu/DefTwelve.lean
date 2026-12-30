import SunHu.DefFan

/-! The infimum in the definition of a good site's error is attained
and equals the maximum of its twelve relative squared-length errors. -/
open LJ LJ.Local LJ.Low Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex

abbrev Spokes := Fin 6 → Plane

def err (l : ℝ) (v : Plane) := |‖v‖^2-l^2|/l^2
def twelve (l : ℝ) (x : Plane) (ν : Spokes) :=
  univ.sup' univ_nonempty (fun j => max (err l (ν j-x)) (err l (ν (j+1)-ν j)))

theorem twelve_nn (l : ℝ) (x : Plane) (ν : Spokes) : 0 ≤ twelve l x ν := by
  apply le_trans _ (le_sup' _ (mem_univ (0:Fin 6)))
  apply le_max_of_le_left
  exact div_nonneg (abs_nonneg _) (sq_nonneg l)

structure Ordering (l : ℝ) (Y : Set Plane) (x : Plane) (ν : Spokes) : Prop where
  vertex : ∀ k, ν k ∈ Y ∧ ν k ≠ x
  all : ∀ y ∈ Y, y ≠ x → ‖y-x‖ ≤ 13/10*l → ∃ k, ν k = y
  oriented : ∀ k, 0 < cross (ν k-x) (ν (k+1)-x)

variable {l θ : ℝ} {Y : Set Plane} {x : Plane} {ν : Spokes}

theorem star_iff (a : 0 < l) :
    HexS l θ Y x ↔ ∃ ν, Ordering l Y x ν ∧ twelve l x ν ≤ θ := by
  have p := sq_pos_of_pos a
  constructor
  · rintro ⟨ν,u,v,h,k,m⟩
    exact ⟨ν,⟨u,v,m⟩,sup'_le _ _ fun i _ =>
      max_le ((div_le_iff₀ p).mpr (h i)) ((div_le_iff₀ p).mpr (k i))⟩
  · rintro ⟨ν,u,v⟩
    have b (i) : max (err l (ν i-x)) (err l (ν (i+1)-ν i)) ≤ θ :=
      (le_sup' (fun j => max (err l (ν j-x)) (err l (ν (j+1)-ν j)))
        (mem_univ i)).trans v
    exact ⟨ν,u.vertex,u.all,fun i => (div_le_iff₀ p).mp ((le_max_left _ _).trans (b i)),
      fun i => (div_le_iff₀ p).mp ((le_max_right _ _).trans (b i)),u.oriented⟩

theorem among (a : 0 < l) (v : Ordering l Y x ν) (s : θ ≤ 1/50) (h : HexS l θ Y x) :
    ∃ q : Fin 6 → Fin 6, Ordering l Y x (ν ∘ q) ∧ twelve l x (ν ∘ q) ≤ θ := by
  obtain ⟨w,p,t⟩ := (star_iff a).mp h
  have d (i : Fin 6) : ‖w i-x‖ ≤ 13/10*l := by
    have z := (le_sup' (fun j => max (err l (w j-x)) (err l (w (j+1)-w j)))
      (mem_univ i)).trans t
    have u := (div_le_iff₀ (sq_pos_of_pos a)).mp ((le_max_left _ _).trans z)
    apply le_of_sq_le_sq _ (by positivity)
    linarith [(abs_le.mp u).2,mul_le_mul_of_nonneg_right s (sq_nonneg l),sq_nonneg l]
  choose q e using fun i => v.all _ (p.vertex i).1 (p.vertex i).2 (d i)
  refine ⟨q,?_⟩
  rw [show ν ∘ q = w from funext e]
  exact ⟨p,t⟩


variable {p : Powers} {ι : Type} {M : ℝ} {y : ι → Plane} {i : ι}

theorem attained (a : 0 ≤ θ) (s : θ ≤ 1/50) (h : test p M y i θ) :
    ∃ ν : Spokes, Ordering p.a (lattice p M y) (p.a • y i) ν ∧
      error p M y i = twelve p.a (p.a • y i) ν ∧ test p M y i (error p M y i) := by
  let x := p.a • y i
  let Y := lattice p M y
  obtain ⟨ν,o,_⟩ := (star_iff p.a_pos).mp h
  let S := univ.filter (fun q : Fin 6 → Fin 6 => Ordering p.a Y x (ν ∘ q))
  let f (q : Fin 6 → Fin 6) := twelve p.a x (ν ∘ q)
  have pos : S.Nonempty := ⟨id,mem_filter.mpr ⟨mem_univ _,o⟩⟩
  obtain ⟨q,v,k⟩ := exists_min_image S f pos
  have good : Ordering p.a Y x (ν ∘ q) := (mem_filter.mp v).2
  have accept : test p M y i (f q) := (star_iff p.a_pos).mpr ⟨_,good,le_rfl⟩
  have lower {r : ℝ} (b : r ≤ θ) (z : test p M y i r) : f q ≤ r := by
    obtain ⟨j,l,t⟩ := among p.a_pos o (b.trans s) z
    exact (k j (mem_filter.mpr ⟨mem_univ _,l⟩)).trans t
  have z : error p M y i = f q := by
    apply le_antisymm (error_bound (twelve_nn _ _ _) accept).2
    apply le_csInf (show {u : ℝ | 0 ≤ u ∧ test p M y i u}.Nonempty from ⟨θ,a,h⟩)
    intro r hr
    rcases le_total r θ with e|e
    · exact lower e hr.2
    · exact (lower le_rfl h).trans e
  exact ⟨_,good,z,z.symm ▸ accept⟩

end SunHu.Defect.Hex
