import Orient.Rec.NearCells

/-! §4.2, selection charges. Bound the multiplicity in physical balls
by counting cells, then sum the inverse square roots over all scales. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec
open Concrete.Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud}

lemma cell_min {x : Plane} {k : ℕ} (hx : (x,k) ∈ selections r j p X) :
    let idx := Record.cellIndex p (r.a.M j / 2^k)
    k ≤ Nat.log 2 (r.a.M j) ∧
    ∀ y, (y,k) ∈ selections r j p X → idx x = idx y → key x ≤ key y := by
  intro idx
  obtain ⟨l,hl,t⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨a,ha,e⟩ := Finset.mem_image.mp t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hl),fun y hy h => ?_⟩
  obtain ⟨m,_,t⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1 h

def reaches (r : Run) (j : ℕ) (p : Period) (z : Plane) (a : Plane × ℕ) :=
  sepDist p a.1 z < 16*(2^a.2*r.spacing j)

set_option maxRecDepth 4000 in
lemma patches_count (hx : r.admissible j p X) (z : Plane) (k : ℕ) :
    ((selections r j p X).filter fun a => a.2 = k ∧ reaches r j p z a).card ≤ 67^2 := by
  let n := r.a.M j / 2^k
  let idx := fun a : Plane × ℕ => Record.cellIndex p n a.1
  let S := (selections r j p X).filter fun a => a.2 = k ∧ reaches r j p z a
  have sm {x : Plane} {s : ℕ} (m : (x,s) ∈ S) :
      (x,s) ∈ selections r j p X ∧ s = k ∧ reaches r j p z (x,s) := Finset.mem_filter.mp m
  change S.card ≤ _
  refine le_trans (Finset.card_le_card_of_injOn idx ?_ ?_) (neighbours_bound p n z 16)
  · rintro ⟨x,t⟩ ht
    have m := (sm (x := x) (s := t) ht).1
    have e := (sm (x := x) (s := t) ht).2.1
    have h := (sm (x := x) (s := t) ht).2.2
    subst t
    have hp : r.a.M j ≠ 0 := by
      intro h
      have g : p.L = r.a.M j * r.spacing j := hx.1
      rw [h,Nat.cast_zero,zero_mul] at g
      exact p.pos.ne' g
    have ge : 2^k ≤ r.a.M j := (Nat.pow_le_pow_right (by decide) (cell_min m).1).trans
      (Nat.pow_log_le_self _ hp)
    have hn : 0 < n := Nat.div_pos ge (by positivity)
    have l : 2^k*r.spacing j ≤ p.L/n := by
      rw [le_div_iff₀ (by positivity),hx.1,mul_comm _ (n:ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast Nat.div_mul_le_self (r.a.M j) (2^k))
        (spacing_pos hx).le
    apply close_index_radius hn (fixed_domain hx (selected_fixed m))
    exact lt_of_lt_of_le h (by push_cast; exact mul_le_mul_of_nonneg_left l (by norm_num))
  rintro ⟨x,s⟩ hs ⟨y,t⟩ ht e
  obtain ⟨m,es,_⟩ := sm hs
  obtain ⟨v,et,_⟩ := sm ht
  subst s t
  exact Prod.ext (key_injective (le_antisymm ((cell_min m).2 _ v e)
    ((cell_min v).2 _ m e.symm))) rfl

def discount (k : ℕ) := (Real.sqrt (2^k))⁻¹

lemma discount_sum (n : ℕ) : ∑ k ∈ Finset.range n, discount k ≤ 4 := by
  have q : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have d (k : ℕ) : discount (k+1) = (Real.sqrt 2)⁻¹*discount k := by
    rw [discount,discount,pow_succ,Real.sqrt_mul (by positivity),mul_inv_rev]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp_rw [d]
    rw [← Finset.mul_sum,show discount 0 = 1 by simp [discount]]
    linarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ (Real.sqrt 2)⁻¹ by positivity)]

theorem overlap (hx : r.admissible j p X) (z : Plane) :
    (∑ a ∈ selections r j p X, if reaches r j p z a then discount a.2 else 0) ≤ 4*67^2 := by
  let I := Finset.range (Nat.log 2 (r.a.M j)+1)
  let A := (selections r j p X).filter (reaches r j p z)
  have m (a) (ha : a ∈ A) : a.2 ∈ I := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (cell_min (Finset.mem_filter.mp ha).1).1)
  rw [← Finset.sum_filter]
  change ∑ a ∈ A, discount a.2 ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) m (fun a => discount a.2)]
  have t : ∑ k ∈ I, discount k ≤ 4 := discount_sum _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t (by norm_num : (0:ℝ) ≤ 67^2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have u : (A.filter fun a => a.2 = k).card ≤ 67^2 := by
    simpa only [A,Finset.filter_filter,and_comm] using patches_count hx z k
  calc
    _ = ∑ _a ∈ A with _a.2 = k, discount k := Finset.sum_congr rfl fun a ha =>
      congrArg _ (Finset.mem_filter.mp ha).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by unfold discount; positivity)

def errorAt (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (z : Plane) :=
  if Good (r.spacing j) r.a.analytic (Concrete.support p Y) z then
    (sInf {v | Good (r.spacing j) v (Concrete.support p Y) z})^2 else 1

lemma errors (r : Run) (j : ℕ) (p : Period) (Y : Cloud) :
    ∑ x ∈ Y, errorAt r j p Y x.1 = deviation p (r.spacing j) r.a.analytic Y +
      failed p (r.spacing j) r.a.analytic Y := by
  let g := fun x : Plane × Bits => Good (r.spacing j) r.a.analytic (Concrete.support p Y) x.1
  have e : (failed p (r.spacing j) r.a.analytic Y:ℝ) = ∑ x ∈ Y, if ¬g x then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [e,deviation]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold errorAt g Concrete.support
  split_ifs <;> simp_all

def localCharge (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (a : Plane × ℕ) :=
  (2:ℝ)^a.2 ≤ r.a.geometryBound / (8*67^2) *
    ∑ x ∈ Y, if reaches r j p x.1 a then errorAt r j p Y x.1 else 0

theorem selections_charge (hx : r.admissible j p X) (hg : 0 ≤ r.a.geometryBound)
    (Y : Cloud) (hc : ∀ a ∈ selections r j p X, localCharge r j p Y a) :
    (∑ a ∈ selections r j p X, Real.sqrt (2^a.2)) ≤ r.a.geometryBound/2*
      (deviation p (r.spacing j) r.a.analytic Y + failed p (r.spacing j) r.a.analytic Y) := by
  let K := r.a.geometryBound/(8*67^2)
  let A := selections r j p X
  let f := fun (a : Plane × ℕ) (x : Plane × Bits) =>
    (if reaches r j p x.1 a then discount a.2 else 0) * errorAt r j p Y x.1
  have l (a) (ha : a ∈ A) : Real.sqrt (2^a.2) ≤ K * ∑ x ∈ Y, f a x := by
    have u := mul_le_mul_of_nonneg_left (show (2:ℝ)^a.2 ≤ K * _ from hc a ha)
      (show 0 ≤ discount a.2 by unfold discount; positivity)
    have e : discount a.2 * 2^a.2 = Real.sqrt (2^a.2) := by
      rw [discount,← div_eq_inv_mul,div_eq_iff (by positivity),Real.mul_self_sqrt (by positivity)]
    rw [e,mul_left_comm,Finset.mul_sum] at u
    refine u.trans_eq (congrArg (K * ·) (Finset.sum_congr rfl fun x _ => ?_))
    unfold f
    split <;> simp
  refine (Finset.sum_le_sum l).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,← errors,show r.a.geometryBound/2 = K*(4*67^2) by
    unfold K; ring,mul_assoc,Finset.mul_sum (s := Y) _ (4*67^2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by unfold K; positivity)
  unfold f
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (overlap hx _) (by unfold errorAt; split <;> positivity)

end Orient.Rec
