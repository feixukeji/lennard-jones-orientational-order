import Orient.Rec.Fibre.Hex

/-! The list includes the whole dihedral orbit, with multiplicities.
All arguments are differences, so changing the lift of the centre cancels. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

def block (s : ℕ) (k : Fin 6) (b : Bool) :=
  let Y := fun X : Patch => X ∘ turn k b
  ([(0,0),(1,0),(0,1),(1,1)] : List Lattice).map (fun d X =>
    grad (Y X) s 0 - grad (Y X) (2*s) (-(s:ℤ) • d)) ++
  if s = 1 then [fun X =>
    let A := Y X (1,0) - Y X 0
    let B := Y X (0,1) - Y X 0
    let C := Y X (-1,1) - Y X 0
    columns A B - columns (B-C) B] else []

def row (s : ℕ) (k : Fin 6) := [false,true].flatMap (block s k)

lemma rotation_perm (s : ℕ) (a : Fin 6) (Y : Patch) :
    ((tests s).map (fun f => f (Y ∘ turn a false))).Perm ((tests s).map (fun f => f Y)) := by
  have rot (k : Fin 6) (b : Bool) :
      (Y ∘ turn a false) ∘ turn k b = Y ∘ turn (a+k) b :=
    funext fun v => congrArg _ (turn_turn _ _ _ v)
  have e (k) : (row s k).map (fun f => f (Y ∘ turn a false)) =
      (row s (a+k)).map (fun f => f Y) := by
    by_cases h : s = 1 <;> simp [row,block,h,rot,turn_turn]
  have t : ((List.finRange 6).map (a+·)).Perm (List.finRange 6) := by
    fin_cases a <;> decide
  change (((List.finRange 6).flatMap (row s)).map _).Perm
    (((List.finRange 6).flatMap (row s)).map _)
  rw [List.map_flatMap,List.map_flatMap]
  simp_rw [e]
  let g := fun k => (row s k).map (fun f => f Y)
  have p : (((List.finRange 6).map (a+·)).flatMap g).Perm ((List.finRange 6).flatMap g) :=
    t.flatMap (fun _ _ => .refl _)
  rw [List.flatMap_map] at p
  exact p

variable {s : ℕ} {X Y : Patch} {z : Plane}

lemma grad_shift (h : ∀ v ∈ ball (4*s), X v = Y v + z) {v : Lattice}
    (a : -(s:ℤ) ≤ v.1) (b : v.1 ≤ 0) (c : -(s:ℤ) ≤ v.2) (d : v.2 ≤ 0)
    {t : ℕ} (ht : t ≤ 2*s) : grad X t v = grad Y t v := by
  unfold grad
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have ii := Finset.mem_range.mp hi
  have jj := Finset.mem_range.mp hj
  let w := v+((i:ℤ),(j:ℤ))
  have m (l : Lattice) (l₀ : 0 ≤ l.1) (l₁ : l.1 ≤ 1) (l₂ : 0 ≤ l.2) (l₃ : l.2 ≤ 1) :
      X (w+l) = Y (w+l)+z := by
    apply h
    rw [in_ball]
    simp only [hex,rad,w,Prod.fst_add,Prod.snd_add,max_le_iff]
    omega
  have e : X w = Y w+z := by simpa using m 0 le_rfl (by decide) le_rfl (by decide)
  change cell X w = cell Y w
  rw [Concrete.cell,Concrete.cell,e,m (1,0) (by decide) le_rfl le_rfl (by decide),
    m (0,1) le_rfl (by decide) (by decide) le_rfl,m (1,1) (by decide) le_rfl (by decide) le_rfl]
  simp only [add_sub_add_right_eq_sub]

lemma test_shift (hs : 1 ≤ s) (h : ∀ v ∈ ball (4*s), X v = Y v + z)
    {f} (hf : f ∈ tests s) : f X = f Y := by
  change f ∈ (List.finRange 6).flatMap (row s) at hf
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hf
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hk
  have e : ∀ v ∈ ball (4*s), (X ∘ turn k b) v = (Y ∘ turn k b) v + z :=
    fun _ hv => h _ ((turn_mem _ _).mpr hv)
  rcases List.mem_append.mp hb with g|g
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp g
    have t := grad_shift e (v := 0) (by simp) le_rfl (by simp) le_rfl (by omega : s ≤ 2*s)
    dsimp only
    rw [t,grad_shift e _ _ _ _ (le_refl (2*s))]
    all_goals simp at hd; rcases hd with rfl|rfl|rfl|rfl <;> simp
  split at g
  · obtain rfl := List.mem_singleton.mp g
    have a (v) (hv : hex v = 1) := e v (in_ball.mpr (by omega))
    dsimp only
    rw [a (1,0) (by decide),a (0,1) (by decide),a (-1,1) (by decide),e 0 (zero_mem _)]
    simp only [add_sub_add_right_eq_sub]
  simp at g

theorem tests_perm (hs : 1 ≤ s) (a : Fin 6) (h : ∀ v ∈ ball (4*s), X v = Y (turn a false v)+z) :
    ((tests s).map (fun f => f X)).Perm ((tests s).map (fun f => f Y)) := by
  have e : (tests s).map (fun f => f X) = (tests s).map (fun f => f (Y ∘ turn a false)) :=
    List.map_inj_left.mpr fun _ hf => test_shift hs h hf
  exact e ▸ rotation_perm s a Y

end Orient.Rec.Fibre
