import Orient.Evo.Low.Dyadic

noncomputable section
open LJ LJ.Local
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M]
abbrev Site (M : ℕ) := Fin M × Fin M

def red (M : ℕ) [NeZero M] (v : Lattice) : Site M := (↑v.1,↑v.2)

lemma red_add (v w : Lattice) : red M (v+w) = red M v + red M w := by
  apply Prod.ext <;> simp [red]

lemma red_mul (v : Lattice) : red M (M • v) = 0 := by
  apply Prod.ext <;> simp [red,nsmul_eq_mul]

def repIdx (i : Site M) : Lattice := (i.1.val,i.2.val)

lemma red_rep (i : Site M) : red M (repIdx i) = i := by
  simp [red,repIdx]

lemma periodic_eq (u : Field M) (i : Site M) (v : Lattice) :
    periodic u i v = u (i+red M v) := by
  unfold periodic
  rw [dite_eq_left (NeZero.pos M)]
  apply congrArg u
  have e (i : Fin M) (v : ℤ) : ((i.val+v) % (M:ℤ)).toNat = (i+(↑v:Fin M)).val := by
    rw [← Fin.val_intCast (n := M),Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self]
  apply Prod.ext
  · exact Fin.ext (e i.1 v.1)
  · exact Fin.ext (e i.2 v.2)

def Axes (e f : Lattice) :=
  ∃ (i : Fin 6) (b : Bool), eu i = e ∧ eu (if b then i-1 else i+1) = f

def patchAt (u : Field M) (x e f : Lattice) : Patch :=
  fun v => u (red M (x + (v.1 • e + v.2 • f)))

variable {a : Params} {U : Correction} {l : ℝ} {u : Field M} {K : ℕ}

lemma test_bound (b : 0 < a.b) (β : 0 < a.β) (h : convexEnergy a U K l M u ≠ ⊤)
    (x : Lattice) {k : ℕ} (hk : k ≤ K) (F : Patch → Plane × Plane)
    (hf : F ∈ tests (2^k)) :
    ‖(F (periodic u (red M x))).1‖ ≤ tol (a.b * Real.sqrt a.β) k := by
  let i := red M x
  let z := frob (F (periodic u i))
  have mem : z ∈ lengths (periodic u i) 0 k :=
    List.mem_map.mpr ⟨F,hf,by simp [z]⟩
  let t := Real.sqrt (2^k) * z / (a.b * Real.sqrt a.β)
  have m : wall t ∈ (scaled a (periodic u i) 0 k).map wall :=
    List.mem_map.mpr ⟨t,List.mem_map.mpr ⟨z,mem,rfl⟩,rfl⟩
  have ht : t < 1 := by
    by_contra! he
    have eq : wall t = ⊤ := by rw [wall,ite_eq_right (by linarith),ite_eq_right (not_lt.mpr he)]
    apply h
    unfold convexEnergy
    rw [ENNReal.sum_eq_top.mpr ⟨i,Finset.mem_univ _,ENNReal.sum_eq_top.mpr
      ⟨k,Finset.mem_range.mpr (by omega),top_unique (eq ▸ List.le_sum_of_mem m)⟩⟩,add_top]
  have d : ‖(F (periodic u i)).1‖ ≤ z := by
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply d.trans
  apply (le_div_iff₀ (by positivity : (0:ℝ) < Real.sqrt (2^k))).mpr
  rw [mul_comm]
  exact ((div_lt_one (by positivity : 0 < a.b * Real.sqrt a.β)).mp ht).le

lemma patch_turn (u : Field M) (x : Lattice) (i : Fin 6) (b : Bool) :
    periodic u (red M x) ∘ turn i b =
      patchAt u x (eu i) (eu (if b then i-1 else i+1)) := by
  funext v
  simp only [Function.comp_apply,patchAt,periodic_eq,red_add,turn]

lemma child_bound (b : 0 < a.b) (β : 0 < a.β) (h : convexEnergy a U K l M u ≠ ⊤)
    {e f : Lattice} (axes : Axes e f) (x : Lattice) {k : ℕ} (hk : k ≤ K) {d : Lattice}
    (hd : d ∈ ([(0,0),(1,0),(0,1),(1,1)] : List Lattice)) :
    let X := patchAt u x e f
    ‖(grad X (2^k) 0).1 - (grad X (2*2^k) (-((2^k:ℕ):ℤ) • d)).1‖ ≤
      tol (a.b * Real.sqrt a.β) k := by
  obtain ⟨i,t,rfl,rfl⟩ := axes
  let F := fun X : Patch =>
    grad (X ∘ turn i t) (2^k) 0 - grad (X ∘ turn i t) (2*2^k) (-((2^k:ℕ):ℤ) • d)
  have hf : F ∈ tests (2^k) := by
    apply List.mem_flatMap.mpr
    refine ⟨i,by simp,List.mem_flatMap.mpr ⟨t,by cases t <;> simp,?_⟩⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨d,hd,rfl⟩)
  simpa only [F,patch_turn,Prod.fst_sub] using test_bound b β h x hk F hf

lemma face_bound (b : 0 < a.b) (β : 0 < a.β) (h : convexEnergy a U K l M u ≠ ⊤)
    {e f : Lattice} (axes : Axes e (e-f)) (x : Lattice) :
    ‖(u (red M (x+f+e)) - u (red M (x+f))) - (u (red M (x+e)) - u (red M x))‖ ≤
      a.b * Real.sqrt a.β := by
  obtain ⟨i,t,he,hf⟩ := axes
  let F := fun X : Patch =>
    let Y := X ∘ turn i t
    let A := Y (1,0) - Y 0
    let B := Y (0,1) - Y 0
    let C := Y (-1,1) - Y 0
    columns A B - columns (B-C) B
  have hm : F ∈ tests (2^0) := by
    apply List.mem_flatMap.mpr
    refine ⟨i,by simp,List.mem_flatMap.mpr ⟨t,by cases t <;> simp,?_⟩⟩
    apply List.mem_append_right
    exact List.mem_singleton_self _
  have q := test_bound b β h (x+f) (Nat.zero_le _) F hm
  simp only [F,columns,Prod.fst_sub,patch_turn,he,hf,patchAt,Prod.fst_zero,Prod.snd_zero,
    one_smul,zero_smul,neg_one_smul,zero_add,add_zero,sub_sub_sub_cancel_right,
    show x+f+(e-f) = x+e by abel,show x+f+(-e+(e-f)) = x by abel,tol,pow_zero,
    Real.sqrt_one,div_one] at q
  exact q

end Orient.Evo.Low
