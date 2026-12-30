import Orient.Correction
import Orient.PerLim

/-! Integrate out the order of the particles, conditioning on the last
particle processed. The factors for conflicts between retained particles
are kept separate, including on the zero set of the hard factor. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

abbrev Sites := Finset Plane
def sites (p : Period) (S : Config) : Sites := (p.central_finite S).toFinset

lemma mem_sites {p : Period} {S : Config} {x : Plane} :
    x ∈ sites p S ↔ x ∈ S.val ∧ x ∈ p.domain := (p.central_finite S).mem_toFinset

lemma nonneg_step (t : ℝ) : 0 ≤ stepFn t := by
  unfold stepFn; split <;> positivity

lemma step_bounds (t : ℝ) : 0 ≤ step01 t ∧ step01 t ≤ 1 := by
  have h := nonneg_step t
  have h' := nonneg_step (1-t)
  unfold step01
  exact ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩

def edge (η : ℝ) (p : Period) (x y : Plane) :=
  step01 ((sepDist (some p) x y - η)/η)

variable {η : ℝ} {p : Period}

lemma edge_symm (η : ℝ) (p : Period) (x y : Plane) : edge η p x y = edge η p y x := by
  have e : sepDist (some p) x y = sepDist (some p) y x := by
    simp only [sepDist]
    rw [← (Equiv.neg (ℤ × ℤ)).iInf_comp]
    refine iInf_congr fun v => ?_
    change ‖x-y+p.shift (-v)‖ = _
    rw [p.shift_neg,show x-y + -p.shift v = -(y-x+p.shift v) by abel,norm_neg]
  rw [edge,edge,e]

def accept (η : ℝ) (p : Period) (X : Sites) (y : Plane) :=
  ∏ x ∈ X, edge η p y x

lemma accept_bounds (η : ℝ) (p : Period) (X : Sites) (y : Plane) :
    0 ≤ accept η p X y ∧ accept η p X y ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (step_bounds _).1,
    Finset.prod_le_one₀ (fun _ _ => (step_bounds _).1) fun _ _ => (step_bounds _).2⟩

def hard (η : ℝ) (p : Period) (X : Sites) :=
  Real.sqrt (∏ x ∈ X, accept η p (X.erase x) x)

lemma hard_plain (η : ℝ) (p : Period) (S : Config) :
    hardFactor η p (plain S p) = hard η p (sites p S) := by
  let g := fun x : Plane => (x,(∅ : Bits))
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  change Real.sqrt (∏ a ∈ (sites p S).image g,
    ∏ b ∈ ((sites p S).image g).erase a, edge η p a.1 b.1) = _
  rw [Finset.prod_image hg.injOn]
  unfold hard
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.image_erase hg,Finset.prod_image hg.injOn]
  rfl

lemma hard_bounds (η : ℝ) (p : Period) (X : Sites) :
    0 ≤ hard η p X ∧ hard η p X ≤ 1 :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr
    (Finset.prod_le_one₀ (fun _ _ => (accept_bounds _ _ _ _).1)
      fun _ _ => (accept_bounds _ _ _ _).2)⟩

lemma hard_insert (η : ℝ) (p : Period) {X : Sites} {x : Plane} (hx : x ∉ X) :
    hard η p (insert x X) = accept η p X x * hard η p X := by
  have e : (∏ y ∈ X, accept η p ((insert x X).erase y) y) =
      accept η p X x * ∏ y ∈ X, accept η p (X.erase y) y := by
    unfold accept
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y hy => ?_
    have h : x ≠ y := by rintro rfl; contradiction
    rw [Finset.erase_insert_of_ne h,Finset.prod_insert (by simp [hx]),edge_symm η p x y]
  rw [hard, Finset.prod_insert hx,Finset.erase_insert hx,e,← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self (accept_bounds _ _ _ _).1]
  rfl

def reject (η : ℝ) (p : Period) : ℕ → Sites → Sites → ℝ
  | 0, _, _ => 1
  | k+1, X, Y => ((∑ x ∈ X, reject η p k (X.erase x) Y) +
      ∑ y ∈ Y, (1 - accept η p X y) * reject η p k X (Y.erase y)) / (k+1 : ℝ)

lemma reject_bounds (η : ℝ) (p : Period) (k : ℕ) (X Y : Sites)
    (h : X.card + Y.card = k) : 0 ≤ reject η p k X Y ∧ reject η p k X Y ≤ 1 := by
  induction k generalizing X Y with
  | zero => simp [reject]
  | succ k ih =>
    have hx (x) (h : x ∈ X) := ih (X.erase x) Y (by
      rw [Finset.card_erase_of_mem h]; have := Finset.card_pos.mpr ⟨_,h⟩; omega)
    have hy (y) (h : y ∈ Y) := ih X (Y.erase y) (by
      rw [Finset.card_erase_of_mem h]; have := Finset.card_pos.mpr ⟨_,h⟩; omega)
    rw [reject]
    refine ⟨div_nonneg (add_nonneg (Finset.sum_nonneg fun x h => (hx x h).1)
      (Finset.sum_nonneg fun y h => mul_nonneg (sub_nonneg.mpr (accept_bounds _ _ _ _).2)
        (hy y h).1)) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
    refine (add_le_add (Finset.sum_le_card_nsmul _ _ 1 fun x h => (hx x h).2)
      (Finset.sum_le_card_nsmul _ _ 1 fun y h => ?_)).trans ?_
    · exact (mul_le_of_le_one_left (hy y h).1 (sub_le_self _ (accept_bounds _ _ _ _).1)).trans
        (hy y h).2
    · simp only [nsmul_eq_mul,mul_one]; exact_mod_cast h.le

lemma reject_empty (η : ℝ) (p : Period) (X : Sites) : reject η p X.card X ∅ = 1 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with e|h
    · simp [e,reject]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr h).ne'
    have h1 (x) (hx : x ∈ X) : reject η p k (X.erase x) ∅ = 1 := by
      simpa only [Finset.card_erase_of_mem hx,hk,Nat.succ_sub_one] using
        ih _ (Finset.erase_ssubset hx)
    rw [hk,reject,Finset.sum_congr rfl h1]
    simp [hk,div_self (by positivity : (k : ℝ) + 1 ≠ 0)]

def prob (η : ℝ) (p : Period) (k : ℕ) (X Y : Sites) :=
  hard η p X * reject η p k X Y

private def lastTerm (η : ℝ) (p : Period) (k : ℕ) (Z X : Sites) (a : Plane) :=
  if a ∈ X then accept η p (X.erase a) a * prob η p k (X.erase a) (Z \ X)
  else (1-accept η p X a) * prob η p k X ((Z \ X).erase a)

private lemma prob_step (η : ℝ) (p : Period) (k : ℕ) (Z X : Sites) (h : X ⊆ Z) :
    prob η p (k+1) X (Z \ X) =
      (∑ a ∈ Z, lastTerm η p k Z X a) / (k+1 : ℝ) := by
  rw [← Finset.sum_sdiff h,prob,reject,← mul_div_assoc,mul_add,
    Finset.mul_sum,Finset.mul_sum,add_comm (∑ _a ∈ Z \ X, _)]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_)
    (Finset.sum_congr rfl fun y hy => ?_)
  · have e := hard_insert η p (Finset.notMem_erase x X)
    rw [Finset.insert_erase hx] at e
    rw [lastTerm,ite_eq_left hx,e,prob,mul_assoc]
  · rw [lastTerm,ite_eq_right (Finset.mem_sdiff.mp hy).2,prob,mul_left_comm]

private lemma sum_last (η : ℝ) (p : Period) (k : ℕ) (Z : Sites) (a : Plane) (ha : a ∈ Z) :
    ∑ X ∈ Z.powerset, lastTerm η p k Z X a =
      ∑ X ∈ (Z.erase a).powerset, prob η p k X (Z.erase a \ X) := by
  have e := Finset.sum_powerset_insert (Finset.notMem_erase a Z)
    (fun X => lastTerm η p k Z X a)
  rw [Finset.insert_erase ha,← Finset.sum_add_distrib] at e
  refine e.trans (Finset.sum_congr rfl fun X hX => ?_)
  have h : a ∉ X := fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hX h)
  have he : (Z \ X).erase a = Z.erase a \ X := by ext b; simp; tauto
  rw [lastTerm, lastTerm,ite_eq_right h,ite_eq_left (Finset.mem_insert_self _ _),
    Finset.erase_insert h,Finset.sdiff_insert,he]
  ring

theorem prob_sum (η : ℝ) (p : Period) (Z : Sites) :
    ∑ X ∈ Z.powerset, prob η p Z.card X (Z \ X) = 1 := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    rcases Z.eq_empty_or_nonempty with e|h
    · simp [e,prob,hard,reject]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr h).ne'
    have h1 (a) (ha : a ∈ Z) : ∑ X ∈ Z.powerset, lastTerm η p k Z X a = 1 := by
      rw [sum_last η p k Z a ha]
      simpa only [Finset.card_erase_of_mem ha,hk,Nat.succ_sub_one] using
        ih _ (Finset.erase_ssubset ha)
    rw [hk,Finset.sum_congr rfl (fun X hX => prob_step η p k Z X (Finset.mem_powerset.mp hX)),
      ← Finset.sum_div,Finset.sum_comm,Finset.sum_congr rfl h1]
    simp [hk,div_self (by positivity : (k : ℝ) + 1 ≠ 0)]

end Orient.Thin
