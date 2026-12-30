import Order.SingleRing
import Order.RingLoss

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec

def testDeficit (r : Run) (B : Book) (j : ℕ) (p : Period) (X : Cloud)
    (u : ℕ × Plane) :=
  let γ := precision r.a
  let b := B.encode γ j p X
  ∀ (ι : Type) [Fintype ι] (S : ι → Set b.Space), (∀ i, MeasurableSet (S i)) →
    (∀ x ∈ B.piece r γ j p b, ∃ i, x ∈ S i) →
    ∀ t : ι → ℝ, (∑ i, exp (-t i)) ≤ 1 →
    ∃ i Q, OnPiece B r γ j p b Q ∧ (∀ᵐ x ∂Q, x ∈ S i) ∧
      ∃ x ∈ S i, ∃ Y, r.admissible j p Y ∧ B.encode γ j p Y = {b with lift := x} ∧
        r.a.β*r.a.geometryBound⁻¹/4 * ringLoss r j p X (b.placed p (∫ z, z ∂Q)) u <
          t i + feeAt r j p b x Y u

lemma select_ring {r : Run} {B : Book} {j : ℕ} {p : Period} {X : Cloud}
    {N : ℕ → Finset Plane} (cold : r.a.Cold) (res : Reserve r.a) :
    let γ := precision r.a
    let b := B.encode γ j p X
    let H := allRings r j p X N
    (∀ Q, OnPiece B r γ j p b Q →
      let Y := b.placed p (∫ x, x ∂Q)
      ∑ u ∈ H, ringLoss r j p X Y u ≤ lossAt r j p Y) →
    (∀ (ι : Type) [Fintype ι] (S : ι → Set b.Space), (∀ i, MeasurableSet (S i)) →
      (∀ x ∈ B.piece r γ j p b, ∃ i, x ∈ S i) →
      ∀ t : ι → ℝ, (∑ i, exp (-t i)) ≤ 1 →
      ∃ i Q, OnPiece B r γ j p b Q ∧ (∀ᵐ x ∂Q, x ∈ S i) ∧
        ∃ x ∈ S i, ∃ Y, r.admissible j p Y ∧ B.encode γ j p Y = {b with lift := x} ∧
          r.a.β*r.a.geometryBound⁻¹/4 * lossAt r j p (b.placed p (∫ z, z ∂Q)) <
            t i + ∑ u ∈ H, feeAt r j p b x Y u) →
    ∃ u ∈ H, testDeficit r B j p X u := by
  intro γ b H bound bad
  let Ω := {Q // OnPiece B r γ j p b Q} × b.Space × Cloud
  let V (q : Ω) := b.placed p (∫ x, x ∂q.1.val)
  let k := r.a.β*r.a.geometryBound⁻¹/4
  let A (S : Set b.Space) (q : Ω) := (∀ᵐ x ∂q.1.val, x ∈ S) ∧ q.2.1 ∈ S ∧
    r.admissible j p q.2.2 ∧ B.encode γ j p q.2.2 = {b with lift := q.2.1}
  have pick := single_ring (ι := ↥H) (P := fun x => x ∈ B.piece r γ j p b)
    (fun q => k*lossAt r j p (V q))
    (fun q u => k*ringLoss r j p X (V q) u.val)
    (fun q u => feeAt r j p b q.2.1 q.2.2 u.val) A
    (fun _ _ sub _ h => ⟨h.1.mono fun _ m => sub m,sub h.2.1,h.2.2⟩)
    (by
      intro q
      rw [← mul_sum]
      have pos : 0 ≤ k := div_nonneg (mul_nonneg cold.1.le
        (inv_nonneg.mpr (zero_le_one.trans res.geom))) (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ pos
      rw [← attach_eq_univ, sum_attach]
      exact bound q.1.val q.1.property)
    (by
      intro J _ S m c t s
      obtain ⟨i,Q,hQ,hs,x,mx,Y,hy,e,h⟩ := bad J S m c t s
      refine ⟨i,(⟨Q,hQ⟩,x,Y),⟨hs,mx,hy,e⟩,?_⟩
      rw [← attach_eq_univ, sum_attach]
      exact h)
  obtain ⟨u,hu⟩ := pick
  refine ⟨u.val,u.property,?_⟩
  intro J _ S m c t s
  obtain ⟨i,q,⟨hs,mx,hy,e⟩,h⟩ := hu J S m c t s
  exact ⟨i,q.1.val,q.1.property,hs,q.2.1,mx,q.2.2,hy,e,h⟩

lemma light_band {r : Run} {B : Book} {j : ℕ} {p : Period} {X : Cloud}
    {u : ℕ × Plane} (cold : r.a.Cold) (res : Reserve r.a)
    (h : testDeficit r B j p X u) :
    let γ := precision r.a
    let b := B.encode γ j p X
    ¬vacant r j p X u ∧ ∃ Q, OnPiece B r γ j p b Q ∧
      bandError r j p (b.placed p (∫ z, z ∂Q)) u < 20*r.a.geometryBound*r.a.c₂ := by
  intro γ b
  obtain ⟨_,Q,onP,_,x,_,Y,_,_,lt⟩ := h Unit (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ) (fun _ _ => ⟨(),Set.mem_univ _⟩) (fun _ => 0) (by simp)
  have pos := zero_lt_one.trans_le res.geom
  have cp := cold.2.2.2.1
  have bp := cold.1
  let Z := b.placed p (∫ z, z ∂Q)
  have le : r.a.β*r.a.geometryBound⁻¹/4 * ringLoss r j p X Z u < 5*r.a.c₂*r.a.β := by
    refine lt.trans_le ?_
    rw [zero_add,feeAt]
    split
    · exact le_rfl
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  have good : ¬vacant r j p X u := by
    intro e
    rw [ringLoss,ite_eq_left e] at le
    linarith only [le,ring_small cold res,mul_nonneg
      (by positivity : 0 ≤ r.a.β*r.a.geometryBound⁻¹/4) (band_nn r j p Z u)]
  rw [ringLoss,ite_eq_right good,add_zero] at le
  refine ⟨good,Q,onP,?_⟩
  change bandError r j p Z u < _
  field_simp at le
  linarith only [le]

theorem light_sample : Uniform D fun r B => ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧ ∃ N, Hierarchy p (step r j) (active r j p X) N ∧
      ∃ u ∈ allRings r j p X N, testDeficit r B j p X u ∧ ¬vacant r j p X u ∧
        let γ := precision r.a
        let b := B.encode γ j p X
        ∃ Q, OnPiece B r γ j p b Q ∧
          bandError r j p (b.placed p (∫ z, z ∂Q)) u < 20*r.a.geometryBound*r.a.c₂ := by
  intro w
  filter_upwards [annular_deficit w,ring_loss w,reserve w] with a defic loss res
  intro num v cold U hu j inp fail
  obtain ⟨p,X,hx,N,net,bad⟩ := defic num v cold U hu j inp fail
  obtain ⟨u,mem,hard⟩ := select_ring (r := D.run a U) (B := D.book a U) (N := N) cold res
    (loss num v cold U hu j inp p X hx N net) bad
  exact ⟨p,X,hx,N,net,u,mem,hard,light_band cold res hard⟩

end Orient.Rec
