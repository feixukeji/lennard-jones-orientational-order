import Orient.Swap.Loc.Room
import Orient.Swap.Loc.Unique

/-! Rotating the first spoke permutes the tests. Each test includes the
reflected copy in its own local frame. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

lemma hex_hd (v : Lattice) : hex v = hd v := by rw [hex,rad,hd,max_assoc]

lemma ball_mem {v : Lattice} {s : ℕ} : v ∈ Concrete.ball s ↔ hex v ≤ s := by
  rw [Concrete.ball,Concrete.box,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  unfold hex rad
  omega

lemma hex_edge {v : Lattice} {s : ℕ} (h : hex v ≤ s) (i : Fin 6) :
    hex (v+eu i) ≤ s+1 := by
  fin_cases i <;> simp [hex,rad,eu] at h ⊢ <;> omega

lemma hex_connected {s : ℕ} (P : Lattice → Prop) (base : P 0)
    (step : ∀ v, hex v ≤ s → ∀ i, hex (v+eu i) ≤ s → P v → P (v+eu i)) :
    ∀ v, hex v ≤ s → P v := by
  suffices ∀ m ≤ s, ∀ v, hex v ≤ m → P v from this s le_rfl
  intro m
  induction m with
  | zero =>
    intro _ v hv
    exact (show v = 0 by simp [hex,rad] at hv; simp [Prod.ext_iff]; omega) ▸ base
  | succ m ih =>
    intro hm v hv
    by_cases h : hex v ≤ m
    · exact ih (by omega) v h
    obtain ⟨i,hi⟩ := hd_step (p := v) (m := m) (by rw [← hex_hd]; omega)
    rw [← hex_hd] at hi
    simpa only [sub_add_cancel] using step (v-eu i) (by omega) i
      (by rw [sub_add_cancel]; omega) (ih (by omega) _ hi)

lemma turn_add (i : Fin 6) (b : Bool) (v u : Lattice) :
    turn i b (v+u) = turn i b v + turn i b u := by
  simp only [turn,Prod.fst_add,Prod.snd_add,add_smul]
  abel

lemma turn_hex (i : Fin 6) (v : Lattice) : hex (turn i false v) = hex v := by
  fin_cases i <;> simp [hex,rad,turn,eu] <;> omega

set_option maxHeartbeats 800000 in
lemma turn_unit (i j : Fin 6) : turn i false (eu j) = eu (i+j) := by
  fin_cases i <;> fin_cases j <;> decide

lemma turn_turn (i j : Fin 6) (b : Bool) : turn i false ∘ turn j b = turn (i+j) b := by
  have smul (k : ℤ) (v : Lattice) : turn i false (k • v) = k • turn i false v := by
    simp only [turn,Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul]
  ext1 v
  change turn i false (v.1 • eu j + v.2 • eu (if b then j-1 else j+1)) = _
  rw [turn_add,smul,smul,turn_unit,turn_unit]
  cases b <;> simp [turn,add_assoc,add_sub_assoc]

lemma test_turn {s : ℕ} {t : Patch → Plane × Plane} (ht : t ∈ tests s) (i : Fin 6) :
    (fun X => t (X ∘ turn i false)) ∈ tests s := by
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,mem,hb⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨i+j,List.mem_finRange _,List.mem_flatMap.mpr ⟨b,mem,?_⟩⟩
  rcases List.mem_append.mp hb with g|g
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp g
    apply List.mem_append.mpr
    left
    refine List.mem_map.mpr ⟨d,hd,?_⟩
    ext1 X
    simp only [Function.comp_assoc,turn_turn]
  split at g
  next hs =>
    rw [List.mem_singleton] at g
    subst t
    refine List.mem_append.mpr (.inr ?_)
    rw [ite_eq_left hs,List.mem_singleton]
    ext1 X
    simp only [Function.comp_assoc,turn_turn]
  contradiction

def aligned (F : Patch) (v : Lattice) (i : Fin 6) (b : Plane) :=
  fun u => F (v+turn i false u) + b

lemma aligned_lengths {k : ℕ} {F G : Patch} {v : Lattice} {i : Fin 6} {b : Plane}
    (eq : ∀ u, hex u ≤ 4*2^k → G u = aligned F v i b u) :
    ∀ x ∈ lengths G 0 k, x ∈ lengths F v k := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨_,test_turn ht i,congrArg frob ?_⟩
  have same := test_local (F := fun u => G (0+u)) (G := aligned F v i b)
    (fun u hu => by rw [zero_add]; exact eq u hu) ht
  let L := (fun u => F (v+u)) ∘ turn i false
  let C : Patch := fun _ => b
  have e : aligned F v i b = (1:ℝ) • L + C := by rw [one_smul]; rfl
  rw [same,e,test_linear ht,test_constant ht (by positivity) (show ConstantDiff C by
    intro _ _; rfl),one_smul,add_zero]

end Orient.Swap
