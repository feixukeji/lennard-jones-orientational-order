import Orient.Swap.Str.Ends
import Orient.Swap.WallCost

/-! A common finite index for the actual middle walls, keeping every
occurrence in the dihedral lists. Work in the Frobenius inner product. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

abbrev MatrixSpace := PiLp 2 (fun _ : Fin 2 => Plane)

def pack (x : Plane × Plane) : MatrixSpace := WithLp.toLp 2 ![x.1,x.2]

lemma pack_norm (x : Plane × Plane) : ‖pack x‖ = frob x := by
  rw [← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
  simp [frob,pack,Fin.sum_univ_two]

lemma pack_add (x y : Plane × Plane) : pack (x+y) = pack x + pack y := by
  ext1 i
  fin_cases i <;> rfl

lemma cell_add (x y : Patch) (v : Lattice) : cell (x+y) v = cell x v + cell y v := by
  apply Prod.ext <;> simp only [Concrete.cell,columns,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,Pi.add_apply] <;> module

lemma grad_add (x y : Patch) (s : ℕ) (v : Lattice) :
    Concrete.grad (x+y) s v = Concrete.grad x s v + Concrete.grad y s v := by
  simp only [Concrete.grad,cell_add,Finset.sum_add_distrib,smul_add]

lemma test_add {s : ℕ} {f : Patch → Plane × Plane} (h : f ∈ tests s) (x y : Patch) :
    f (x+y) = f x + f y := by
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  have g : (x+y) ∘ turn k b = (x ∘ turn k b)+(y ∘ turn k b) := rfl
  rcases List.mem_append.mp h with h|h
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    simp only [g,grad_add]
    abel
  split at h
  · obtain rfl := List.mem_singleton.mp h
    apply Prod.ext <;> simp only [Function.comp_apply,Pi.add_apply,columns,Prod.fst_add,
      Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> module
  simp at h

structure Test where
  root : Lattice
  level : ℕ
  fn : Patch → Plane × Plane

def Test.eval (t : Test) (a : Params) (j : ℕ) (x : Patch) :=
  (Real.sqrt (2^t.level)/(a.b * Real.sqrt a.β)) •
    pack (t.fn (fun u => common (a.R j) x (t.root+u)))

def indices (a : Params) (j : ℕ) :=
  ((Concrete.box (5*a.R j)).filter fun v => 3*a.R j ≤ 2*rad v ∧ 4*rad v < 19*a.R j).toList.flatMap
    fun v => (List.range (a.topBit j+1)).flatMap fun k =>
      (tests (2^k)).map (Test.mk v k)

abbrev Index (a : Params) (j : ℕ) := Fin (indices a j).length
def argument (a : Params) (j : ℕ) (i : Index a j) := ((indices a j).get i).eval a j

variable {a : Params} {j : ℕ}

lemma index_spec (i : Index a j) :
    let t := (indices a j).get i
    3*a.R j ≤ 2*rad t.root ∧ 4*rad t.root < 19*a.R j ∧
      t.level ≤ a.topBit j ∧ t.fn ∈ tests (2^t.level) := by
  have h := List.get_mem (indices a j) i
  obtain ⟨v,m,g⟩ := List.mem_flatMap.mp h
  obtain ⟨k,u,d⟩ := List.mem_flatMap.mp g
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp d
  rw [← eq]
  obtain ⟨s,t⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp m)).2
  exact ⟨s,t,Nat.le_of_lt_succ (List.mem_range.mp u),hf⟩

lemma argument_add (i : Index a j) (x y : Patch) :
    argument a j i (x+y) = argument a j i x + argument a j i y := by
  let t := (indices a j).get i
  let input (z : Patch) (v : Lattice) := common (a.R j) z (t.root+v)
  have add : input (x+y) = input x + input y := by
    ext1 v
    simp [input,common,Run.mask]
    split <;> simp
  have he : t.fn ∈ tests (2^t.level) := (index_spec i).2.2.2
  unfold argument Test.eval
  rw [show (fun u => common (a.R j) (x+y) (((indices a j).get i).root+u)) = input x + input y
    from add,test_add he,pack_add,smul_add]

lemma middle_list (hb : 0 < a.b) (j : ℕ) (p : Period) (ν : Channel) (x : Patch) :
    middle a j p ν (common (a.R j) x) =
      List.ofFn (fun i : Index a j => ‖argument a j i x‖) := by
  have eq : List.ofFn (fun i : Index a j => ‖argument a j i x‖) =
      (indices a j).map (fun t => ‖t.eval a j x‖) := by
    conv_rhs => arg 2; rw [← List.ofFn_get (indices a j)]
    rw [List.map_ofFn]
    rfl
  rw [eq]
  have v (k : ℕ) : ‖Real.sqrt (2^k)/(a.b*Real.sqrt a.β)‖ = Real.sqrt (2^k)/(a.b*Real.sqrt a.β) :=
    Real.norm_of_nonneg (by positivity)
  simp only [middle,indices,List.map_flatMap,List.map_map,scaled,lengths,Function.comp_def,
    Test.eval,norm_smul,v,pack_norm]
  simp only [div_mul_eq_mul_div]

lemma barrier_sum {U : Correction} (hb : 0 < a.b) (j : ℕ) (p : Period) (ν : Channel)
    (x : Patch) : barriers (run a U) j p ν x = ∑ i : Index a j, ψ ‖argument a j i x‖ := by
  change ((middle a j p ν (common (a.R j) x)).map ψ).sum = _
  rw [middle_list hb,List.map_ofFn,List.sum_ofFn]
  rfl

lemma argument_total {R k : ℕ} {both : Bool} (i : Index a j) (x y : Patch) :
    argument a j i (exchange R k both x y) + argument a j i (exchange R k both y x) =
      argument a j i x + argument a j i y := by
  rw [← argument_add,← argument_add]
  congr 1
  ext1 v
  simp only [exchange,White.blend,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,scale]
  module

end Orient.Swap.Str
