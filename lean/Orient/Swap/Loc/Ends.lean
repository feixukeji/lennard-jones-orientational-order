import Orient.Swap.Loc.Feasible

/-! Removing the pin and the change-of-variables terms from (6.5).
All four support types use the same functions on the two end masks. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

def outerField (R : ℕ) (F : Patch) := Run.mask (fun n => 9*R ≤ 2*n) F
def innerField (R : ℕ) (F : Patch) := Run.mask (· < 2*R) F

lemma pin_outer (R M : ℕ) (F : Patch) :
    pinEnergy R (Run.periodField M (outerField R F)) = pinEnergy R (Run.periodField M F) := by
  have e : ∑ i ∈ pinSet R M, Run.periodField M (outerField R F) i =
      ∑ i ∈ pinSet R M, Run.periodField M F i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_,h,_⟩ := Finset.mem_filter.mp hi
    unfold Run.periodField outerField Run.mask
    exact ite_eq_left (by omega)
  rw [pinEnergy,pinEnergy,e]

lemma complete_count (R : ℕ) : (supplied R false true).card = (100*R)^2 := by
  simp [supplied,Concrete.square,Finset.card_product,Int.card_Ico,pow_two]
  rw [show ((100:ℤ)*R).toNat = 100*R by omega]

lemma supplied_count (R : ℕ) (o t : Bool) :
    (supplied R o t).card + (supplied R true false).card =
      (supplied R o false).card + (supplied R true t).card := by
  cases o <;> cases t
  · rfl
  case true.false => rfl
  case true.true => exact add_comm _ _
  have e : supplied R false false ∪ supplied R true true = supplied R false true := by
    ext v
    simp only [supplied,Finset.mem_union,Finset.mem_filter]
    simp only [Bool.true_eq_false,Bool.false_eq_true,false_or,true_or,true_and,and_true]
    grind
  have h : supplied R false false ∩ supplied R true true = supplied R true false := by
    ext v
    simp only [supplied,Finset.mem_inter,Finset.mem_filter]
    simp; tauto
  rw [← e,← h,Finset.card_union_add_card_inter]

def unpinned (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (e : Seam) :=
  if e.periodic then
    if e.oldCore then -Real.log (r.W j q e.physical)
    else (r.complete j (r.spacing j) (r.a.M j) (Run.periodField (r.a.M j) e.field)).toReal -
      (r.a.M j : ℝ)^2 * (r.a.β*(r.a.μ-LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j)) +
        r.site (r.zeroBit j) (r.spacing j))
  else -Real.log (r.gamma j p ν e.physical) - r.localH j p ν e.physical

def EndMass (r : Run) (j : ℕ) (p q : Period) (ν : Channel) :=
  ∃ (G : Patch → ℝ) (L : Bool → Cloud → Patch → ℝ) (B : Bool → Patch → ℝ),
    ∀ e ∈ r.seams j p ν,
      let R := r.a.R j
      |unpinned r j p q ν e - (G (annField R e.field) +
        L e.oldCore e.core (innerField R e.field) + B e.periodic (outerField R e.field))| ≤
        r.a.margin j

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}

lemma weight_terms (he : e ∈ (run a U).seams j p ν) :
    let r := run a U
    let R := a.R j
    (-r.logWeight j p q ν e) = unpinned r j p q ν e +
      (supplied R e.oldCore false).card*Real.log a.β +
      (((supplied R true e.periodic).card:ℝ)-(supplied R true false).card)*Real.log a.β +
      (if e.periodic then pinEnergy R (Run.periodField (a.M j) (outerField R e.field)) else 0) := by
  intro r R
  have card : e.supplied = (supplied R e.oldCore e.periodic).card := he.2.1
  have eq : (e.supplied:ℝ) = (supplied R e.oldCore false).card +
      (((supplied R true e.periodic).card:ℝ)-(supplied R true false).card) := by
    rw [card,← add_sub_assoc,eq_sub_iff_add_eq]
    exact_mod_cast supplied_count R e.oldCore e.periodic
  simp only [Run.logWeight,unpinned,pin_outer,show r.a = a from rfl,show a.R j = R from rfl]
  by_cases ht : e.periodic = true
  · by_cases ho : e.oldCore = true
    · simp only [ht,ho,↓reduceIte] at eq ⊢
      rw [eq]
      ring!
    have no : e.oldCore = false := Bool.eq_false_iff.mpr ho
    have size : (a.M j:ℝ)^2 = (e.supplied:ℝ) := by
      rw [card,ht,no,complete_count,Nat.cast_pow]
      rfl
    simp only [ht,no,↓reduceIte,Bool.false_eq_true] at eq ⊢
    rw [size,eq]
    ring!
  simp only [ht,Bool.false_eq_true,↓reduceIte,eq]
  ring

theorem ends_of_mass
    (feas : ∀ e ∈ (run a U).seams j p ν, MidFeasible (run a U) j p ν e)
    (mass : EndMass (run a U) j p q ν) :
    Ends (run a U) j p q ν := by
  let r := run a U
  let R := a.R j
  obtain ⟨G,L,B,h⟩ := mass
  let mid := fun F => ((r.middle j p ν F).map (fun z => (wall z).toReal)).sum
  refine ⟨fun F => G F - mid F,
    fun o D F => L o D F + (supplied R o false).card * Real.log a.β,
    fun t F => B t F +
      (((supplied R true t).card:ℝ)-(supplied R true false).card)*Real.log a.β +
      (if t then pinEnergy R (Run.periodField (a.M j) F) else 0),fun e he =>
        ⟨feas e he,?_⟩⟩
  dsimp only
  rw [weight_terms he,sub_add_cancel]
  apply le_trans (le_of_eq ?_) (h e he)
  unfold annField innerField outerField R
  simp only [show (run a U).a.R j = a.R j from rfl]
  congr 1
  abel

end Orient.Swap
