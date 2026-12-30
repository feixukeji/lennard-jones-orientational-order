import Orient.Design.Basic

/-! Lift separation and connectivity of the supplied reference labels. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

lemma shift_sub (p : Period) (v w : Lattice) : p.shift (v-w) = p.shift v - p.shift w := by
  rw [Period.shift,← triPoint_sub,map_sub]
  rfl

lemma shift_zero (p : Period) : p.shift 0 = 0 := by
  simpa using shift_sub p 0 0

lemma sep_le (p : Period) (x y : Plane) (v : Lattice) :
    sepDist p x y ≤ ‖x-y+p.shift v‖ :=
  ciInf_le (show BddBelow (range fun i => ‖x-y+p.shift i‖) from
    ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩) v

lemma sep_norm (p : Period) (x y : Plane) : sepDist p x y ≤ ‖x-y‖ := by
  simpa only [shift_zero,add_zero] using sep_le p x y 0

lemma wrap_lift (p : Period) (x : Plane) : ∃ v, x = p.wrap x + p.shift v := by
  unfold Period.wrap
  split
  · next h => exact h.choose_spec.2
  exact ⟨0,by rw [shift_zero,add_zero]⟩

lemma lift_sep {p : Period} {η : ℝ} {X : Cloud} (h : separated p η X)
    {x y : Plane × Bits} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (v w : Lattice) :
    η < ‖(x.1+p.shift v) - (y.1+p.shift w)‖ := by
  have l := (h _ hx _ hy hne).trans_le (sep_le p _ _ (v-w))
  rwa [shift_sub,← add_sub_add_comm] at l

lemma up_sep {p : Period} {η : ℝ} {X : Cloud} (h : separated p η X) (z : Plane) :
    separated none η (X.image fun x => (liftAt p z x.1,x.2)) := by
  intro u hu t ht ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
  have hxy : x ≠ y := fun e => ne (by rw [e])
  change η < ‖liftAt p z x.1 - liftAt p z y.1‖
  let idx (x : Plane) :=
    let d := (rotP p.angle).symm (x-z)
    (⌊(d 0 - d 1 / Real.sqrt 3)/p.L + 1/2⌋, ⌊2*d 1/Real.sqrt 3/p.L + 1/2⌋)
  change η < ‖x.1-p.shift (idx x.1) - (y.1-p.shift (idx y.1))‖
  have l := (h _ hx _ hy hxy).trans_le (sep_le p _ _ (idx y.1 - idx x.1))
  rw [shift_sub] at l
  convert l using 2
  abel

lemma wrapped_sep {p : Period} {η : ℝ} {X : Cloud} (h : separated p η X)
    (hL : η ≤ p.L) {x y : Plane} (hx : (p.wrap x,∅) ∈ X)
    (hy : (p.wrap y,∅) ∈ X) (ne : x ≠ y) : η ≤ ‖x-y‖ := by
  obtain ⟨v,hv⟩ := wrap_lift p x
  obtain ⟨w,hw⟩ := wrap_lift p y
  by_cases e : p.wrap x = p.wrap y
  · have neq : v-w ≠ 0 := fun g => ne (by rw [hv,hw,e,sub_eq_zero.mp g])
    rw [hv,hw,e,add_sub_add_left_eq_sub,← shift_sub,Period.shift,LinearIsometryEquiv.norm_map]
    refine hL.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [norm_triPoint_sq]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨v-w,neq⟩)
  rw [hv,hw]
  exact (lift_sep h hx hy (fun g => e (congrArg Prod.fst g)) v w).le

lemma domain_ball (p : Period) : p.domain ⊆
    Metric.closedBall (0:Plane) (‖p.shift (1,0)‖ + ‖p.shift (0,1)‖) := by
  rintro _ ⟨s,hs,t,ht,rfl⟩
  refine mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg ht.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs.2.le)
    (mul_le_of_le_one_left (norm_nonneg _) ht.2.le)

lemma count_domain {η : ℝ} (hη : 0 < η) (p : Period) :
    ∃ N : ℕ, ∀ X, separated p η X → (∀ x ∈ X, x.1 ∈ p.domain) → X.card ≤ N := by
  obtain ⟨K,_,_,_,count⟩ := packing_all hη
  let r := ‖p.shift (1,0)‖ + ‖p.shift (0,1)‖
  refine ⟨⌈K*(1+r^2)^2⌉₊,fun X hs hx => ?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (count X Prod.fst (fun x h y g ne => (hs x h y g ne).le.trans
    (sep_norm p _ _)) 0 r (by unfold r; positivity) ?_).trans (Nat.le_ceil _)
  intro x h
  rw [sub_zero]
  exact mem_closedBall_zero_iff.mp (domain_ball p (hx x h))

def ringSet (R : ℕ) := supplied R true true

lemma ring_mem {R : ℕ} {x y : ℤ} : (x,y) ∈ ringSet R ↔
    (-(50:ℤ)*R ≤ x ∧ x < 50*R) ∧ (-(50:ℤ)*R ≤ y ∧ y < 50*R) ∧
      (R ≤ x.natAbs ∨ R ≤ y.natAbs) := by
  simp only [ringSet,supplied,Concrete.square,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,
    rad,Bool.true_eq_false, false_or, true_or, and_true,le_max_iff]
  omega

private lemma line {R : ℕ} (P : ℤ → Prop)
    (step : ∀ x y, -(50:ℤ)*R ≤ x → x < 50*R → -(50:ℤ)*R ≤ y → y < 50*R →
      (y-x).natAbs = 1 → P x → P y)
    (base : P (-(50:ℤ)*R)) :
    ∀ x, -(50:ℤ)*R ≤ x → x < 50*R → P x := by
  intro x lo hi
  induction x, lo using Int.leInduction with
  | base => exact base
  | succ x hx ih => exact step x _ hx (by omega) (by omega) hi (by omega) (ih (by omega))

lemma ring_connected {R : ℕ} (hR : 0 < R) (P : Lattice → Prop)
    (step : ∀ v ∈ ringSet R, ∀ w ∈ ringSet R, hex (w-v) = 1 → P v → P w)
    (base : P (-(50:ℤ)*R,-(50:ℤ)*R)) : ∀ v ∈ ringSet R, P v := by
  have row (y : ℤ) (lo : -(50:ℤ)*R ≤ y) (hi : y < 50*R) (edge : R ≤ y.natAbs) :
      P (-(50:ℤ)*R,y) → ∀ x, -(50:ℤ)*R ≤ x → x < 50*R → P (x,y) := by
    refine line (R := R) (fun x => P (x,y)) fun i j a b c d e =>
      step _ (ring_mem.mpr ⟨⟨a,b⟩,⟨lo,hi⟩,.inr edge⟩) _
        (ring_mem.mpr ⟨⟨c,d⟩,⟨lo,hi⟩,.inr edge⟩) ?_
    simp [hex,rad,e]
  have col (x : ℤ) (lo : -(50:ℤ)*R ≤ x) (hi : x < 50*R) (edge : R ≤ x.natAbs) :
      P (x,-(50:ℤ)*R) → ∀ y, -(50:ℤ)*R ≤ y → y < 50*R → P (x,y) := by
    refine line (R := R) (fun y => P (x,y)) fun i j a b c d e =>
      step _ (ring_mem.mpr ⟨⟨lo,hi⟩,⟨a,b⟩,.inl edge⟩) _
        (ring_mem.mpr ⟨⟨lo,hi⟩,⟨c,d⟩,.inl edge⟩) ?_
    simp [hex,rad,e]
  rintro ⟨x,y⟩ h
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e|e⟩ := ring_mem.mp h
  · exact col x a b e (row _ le_rfl (by omega) (by omega) base x a b) y c d
  exact row y c d e (col _ le_rfl (by omega) (by omega) base y c d) x a b

end Orient.Swap
