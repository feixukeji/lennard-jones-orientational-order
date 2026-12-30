import Order.TestCover
import Order.DropWalls

/-! Record one binary answer per annulus before singling out a
realization of the conditioned law. This makes the deletion set depend
only on the conditioning and its mean. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec

def flagged (r : Run) (j : ℕ) (p : Period) (b : Record)
    (H : Finset (ℕ × Plane)) (x : b.Space) :=
  H.filter fun u => x ∈ wallHit r j p b u.1 u.2

lemma flag_event {r : Run} {j : ℕ} {p : Period} {b : Record}
    (H F : Finset (ℕ × Plane)) :
    MeasurableSet {x | flagged r j p b H x = F} := by
  have m : Fibre.Event fun x : b.Space => ∀ u : ↥(H ∪ F),
      (u.val ∈ H ∧ x ∈ wallHit r j p b u.val.1 u.val.2) ↔ u.val ∈ F :=
    Fibre.Event.all fun u =>
      ((Fibre.Event.const _).and (wall_event _ _)).iff (Fibre.Event.const _)
  apply m.cong
  intro x
  constructor
  · intro h
    ext u
    by_cases t : u ∈ H ∪ F
    · exact mem_filter.trans (h ⟨u,t⟩)
    simp only [mem_union,not_or] at t
    simp [flagged,t.1,t.2]
  intro h u
  exact mem_filter.symm.trans (Finset.ext_iff.mp h u.val)

lemma flag_fee {α ι : Type} [Fintype ι] (H : Finset α) (t : ι → ℝ)
    (small : ∑ i, exp (-t i) ≤ 1) :
    (∑ d : ι × ↥H.powerset, exp (-(t d.1 + H.card))) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  have n : ((Fintype.card ↥H.powerset):ℝ) ≤ exp H.card := by
    rw [Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    have two : 2 ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) two H.card
  refine le_trans (sum_le_sum fun i _ => ?_) small
  simp only [sum_const,card_univ,nsmul_eq_mul,neg_add,exp_add,exp_neg]
  rw [mul_left_comm,← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (exp_pos _)).mpr n)

theorem wall_flags : Uniform D fun r B => ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧ ∃ N, Hierarchy p (step r j) (active r j p X) N ∧
    let γ := precision r.a
    let b := B.encode γ j p X
    let H := allRings r j p X N
    ∀ (ι : Type) [Fintype ι] (S : ι → Set b.Space), (∀ i, MeasurableSet (S i)) →
    (∀ x ∈ B.piece r γ j p b, ∃ i, x ∈ S i) →
    ∀ t : ι → ℝ, (∑ i, exp (-t i)) ≤ 1 →
    ∃ i Q, OnPiece B r γ j p b Q ∧ (∀ᵐ x ∂Q, x ∈ S i) ∧
      ∃ x ∈ S i, ∃ Y, r.admissible j p Y ∧ B.encode γ j p Y = {b with lift := x} ∧
        testReserve r j p X N (b.placed p (∫ z, z ∂Q)) 0 + exits r j p Y +
          (flagged r j p b H x).card * (8*r.a.c₂*r.a.β) < t i + H.card := by
  intro w
  filter_upwards [test_cover w,drop_walls w] with a tests drop
  intro num v cold U hu j inp fail
  let r := D.run a U
  let B := D.book a U
  obtain ⟨p,X,hx,N,net,large⟩ := tests num v cold U hu j inp fail
  refine ⟨p,X,hx,N,net,?_⟩
  intro γ b H ι _ S ms cover t small
  let A (d : ι × ↥H.powerset) := S d.1 ∩ {x | flagged r j p b H x = d.2.val}
  have all (x) (mx : x ∈ B.piece r γ j p b) : ∃ d, x ∈ A d := by
    obtain ⟨i,hi⟩ := cover x mx
    exact ⟨(i,⟨_,mem_powerset.mpr (filter_subset _ _)⟩),hi,rfl⟩
  obtain ⟨⟨i,F⟩,Q,onP,supp,less⟩ := large _ A (fun d => (ms _).inter (flag_event _ _))
    all (fun d => t d.1 + H.card) (flag_fee H t small)
  obtain ⟨skip,pay⟩ := drop num v cold U hu j inp p X hx N net Q onP F.val (mem_powerset.mp F.property)
  obtain ⟨x,⟨mx,flag⟩,Y,adm,recY,ineq⟩ := less skip
  refine ⟨i,Q,onP,supp.mono fun _ h => h.1,x,mx,Y,adm,recY,?_⟩
  change flagged r j p b H x = F.val at flag
  have saved := pay x ⟨Y,adm,recY⟩ (by
    intro u m
    rw [← flag] at m
    exact (mem_filter.mp m).2)
  rw [← flag] at saved
  simp only [testReserve,Nat.cast_zero,mul_zero,sub_zero] at ineq ⊢
  linarith only [ineq,saved]

end Orient.Rec
