import Orient.Vib.Fin.Homogeneous

/-! The actual list of complete-torus wall tests, as linear maps to four
real coordinates. Use `Fin length` so repeated tests keep their weights. -/
noncomputable section
open LJ Finset Real Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

lemma cell_linear (X Y : Patch) (t : ℝ) (v : Lattice) :
    cell (X+t • Y) v = cell X v + t • cell Y v := by
  simp only [cell,columns,Pi.add_apply,Pi.smul_apply]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;> module

lemma grad_linear (X Y : Patch) (t : ℝ) (s : ℕ) (v : Lattice) :
    grad (X+t • Y) s v = grad X s v + t • grad Y s v := by
  simp only [grad,cell_linear,sum_add_distrib,← smul_sum]
  module

lemma test_linear {s : ℕ} {f : Patch → Plane × Plane} (hf : f ∈ tests s)
    (X Y : Patch) (t : ℝ) : f (X+t • Y) = f X + t • f Y := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hf
  obtain ⟨k,_,b,_,g⟩ := hf
  rcases g with ⟨v,_,rfl⟩|g
  · dsimp only
    rw [show (X+t • Y) ∘ turn k b = X ∘ turn k b + t • (Y ∘ turn k b) from rfl,
      grad_linear,grad_linear,smul_sub]
    abel
  split at g
  · obtain rfl := List.mem_singleton.mp g
    simp only [columns,Function.comp_apply,Pi.add_apply,Pi.smul_apply]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd] <;> module
  contradiction

def four : (Plane × Plane) →ₗ[ℝ] Vec 4 where
  toFun z := WithLp.toLp 2 ![z.1 0,z.1 1,z.2 0,z.2 1]
  map_add' := by intro u v; ext j; fin_cases j <;> rfl
  map_smul' := by intro t u; ext j; fin_cases j <;> rfl

lemma four_norm (z : Plane × Plane) : ‖four z‖ = frob z := by
  rw [frob,← Real.sqrt_sq (norm_nonneg (four z)),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  congr 1
  simp [four,Fin.sum_univ_succ]
  ring

abbrev Test (k : ℕ) := Fin (tests (2^k)).length

variable {M : ℕ}

def contrast (i : Sites M) (k : ℕ) (j : Test k) : Field M →L[ℝ] Vec 4 := by
  let f := (tests (2^k)).get j
  let F := fun u : Field M => four (f (periodic u i))
  have lin (u v : Field M) (t : ℝ) : F (u+t • v) = F u + t • F v := by
    have p : periodic (u+t • v) i = periodic u i + t • periodic v i := by
      funext d
      simp only [reindex ((Nat.zero_le _).trans_lt i.1.isLt),Pi.add_apply,Pi.smul_apply]
    dsimp only [F,f]
    rw [p,test_linear (List.get_mem _ j),map_add,map_smul]
  have z : F 0 = 0 := by
    have w := lin 0 0 1
    simp only [one_smul,add_zero] at w
    exact (add_right_inj (F 0)).mp ((add_zero _).trans w) |>.symm
  exact LinearMap.toContinuousLinearMap
    { toFun := F
      map_add' := fun x y => by simpa using lin x y 1
      map_smul' := fun t y => by simpa [z] using lin 0 y t }

def wallMap (a : Params) (i : Sites M) (k : ℕ) (j : Test k) : Field M →L[ℝ] Vec 4 :=
  (√(2^k)/(a.b*√a.β)) • contrast i k j

lemma wallMap_norm {a : Params} (hb : 0 < a.b) (i : Sites M) (k : ℕ) (j : Test k)
    (u : Field M) :
    ‖wallMap a i k j u‖ =
      √(2^k)*frob ((tests (2^k)).get j (periodic u i))/(a.b*√a.β) := by
  rw [wallMap,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  change _ * ‖four _‖ = _
  rw [four_norm,div_mul_eq_mul_div]

lemma list_index {α : Type} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum ((congrArg (List.map f) (List.ofFn_get l)).symm.trans List.map_ofFn)

lemma active_eq {a : Params} (hb : 0 < a.b) (n top : ℕ) (u : Field M) :
    active a n top u = ∑ i, ∑ k ∈ range (top+1), ∑ j : Test k,
      Radial.cut (Radial.join n) ‖wallMap a i k j u‖ := by
  simp only [active,scaled,lengths,zero_add,List.map_map,Function.comp_def,list_index,
    wallMap_norm hb]

end Orient.Vib.Mod
