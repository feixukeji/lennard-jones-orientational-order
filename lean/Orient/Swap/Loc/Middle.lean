import Orient.Swap.Loc.Contrast

/-! The middle walls of the complete reference period see exactly the
masked annulus. No smooth small-gradient comparison is needed for them. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j R : ℕ} {p : Period} {ν : Channel} {e : Seam}
  {v u : Lattice} {F : Patch} {k : ℕ}

def midRoot (R : ℕ) (v : Lattice) := 3*R ≤ 2*rad v ∧ 4*rad v < 19*R

lemma mid_inside (m : midRoot R v) (b : 16*2^k ≤ R) (hu : hex u ≤ 4*2^k) :
    R ≤ rad (v+u) ∧ rad (v+u) < 5*R := by
  obtain ⟨lo,hi⟩ := m
  have e : rad u ≤ 4*2^k := (le_max_left _ _).trans hu
  simp only [rad,Prod.fst_add,Prod.snd_add] at lo hi e ⊢
  omega

def annField (R : ℕ) (F : Patch) := Run.mask (fun n => R ≤ n ∧ n < 5*R) F

lemma mid_mask (m : midRoot R v) (b : 16*2^k ≤ R) :
    scaled a (annField R F) v k = scaled a F v k := by
  exact scaled_congr a fun _ hu => ite_eq_left (mid_inside m b hu)

lemma period_middle (m : midRoot R v) (b : 16*2^k ≤ R) :
    ∃ i : Fin (100*R) × Fin (100*R),
      scaled a F v k = scaled a (periodic (Run.periodField (100*R) F) i) 0 k := by
  obtain ⟨lo,hi⟩ := m
  have rp : 0 < R := by omega
  unfold rad at hi lo
  let i : Fin (100*R) := ⟨(v.1+↑(100*R/2:ℕ)).toNat,by omega⟩
  let j : Fin (100*R) := ⟨(v.2+↑(100*R/2:ℕ)).toNat,by omega⟩
  refine ⟨(i,j),scaled_congr a fun u hu => ?_⟩
  obtain ⟨_,h⟩ := mid_inside (v := v) ⟨lo,hi⟩ b hu
  simp only [rad,Prod.fst_add,Prod.snd_add] at h
  have ei : ((i.val:ℤ)+u.1) % ↑(100*R:ℕ) = i.val+u.1 :=
    Int.emod_eq_of_lt (by unfold i; dsimp; omega) (by unfold i; dsimp; omega)
  have ej : ((j.val:ℤ)+u.2) % ↑(100*R:ℕ) = j.val+u.2 :=
    Int.emod_eq_of_lt (by unfold j; dsimp; omega) (by unfold j; dsimp; omega)
  simp only [zero_add,periodic,show 0 < 100*R by omega,↓reduceDIte,Run.periodField,ei,ej]
  apply congrArg F
  simp only [Prod.ext_iff,i,j,Prod.fst_add,Prod.snd_add]
  omega

lemma list_strict {zs : List ℝ} (h : (zs.map wall).sum ≠ ⊤) :
    ∀ z ∈ zs, z < 1 := by
  induction zs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons] at h
    obtain ⟨hx,hs⟩ := ENNReal.add_ne_top.mp h
    intro y hy
    rcases List.mem_cons.mp hy with rfl|g
    · by_contra! ge
      exact hx (by rw [wall,ite_eq_right (by linarith),ite_eq_right (not_lt.mpr ge)])
    exact ih hs y g

def MidFeasible (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  ∀ z ∈ r.middle j p ν (annField (r.a.R j) e.field), z ∈ Ico (0:ℝ) 1

lemma middle_of_roots (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (h : ∀ w, midRoot (a.R j) w → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a e.field w k, z < 1) :
    MidFeasible (run a U) j p ν e := by
  intro z hz
  change z ∈ middle a j p ν (annField (a.R j) e.field) at hz
  obtain ⟨w,hw,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨k,hk,hz⟩ := List.mem_flatMap.mp hz
  have m : midRoot (a.R j) w := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
  have u := Nat.le_of_lt_succ (List.mem_range.mp hk)
  rw [mid_mask m (test_size rs n u)] at hz
  exact ⟨scaled_nn v.2.2.2.2.2.2.2.1 hz,h w m k u z hz⟩

theorem ideal_middle (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (he : e ∈ (run a U).seams j p ν) (ht : e.periodic = true) (hf : e.oldCore = false) :
    MidFeasible (run a U) j p ν e := by
  have good := he.2.2
  simp only [ht,hf,Bool.false_eq_true,↓reduceIte] at good
  let r := run a U
  change convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.M j)
    (Run.periodField (a.M j) e.field) ≠ ⊤ at good
  unfold convexEnergy at good
  have walls := (ENNReal.add_ne_top.mp good).2
  refine middle_of_roots rs n v fun w m k hk => ?_
  obtain ⟨i,eq⟩ := period_middle (a := a) (F := e.field) m (test_size rs n hk)
  rw [eq]
  exact list_strict (ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp walls i (Finset.mem_univ i))
    k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

end Orient.Swap
