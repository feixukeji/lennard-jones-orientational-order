import Order.SuccessSet
import Order.WallFlags

/-! A counterexample to the rare event bound gives a common sample
for any further choice of measurable tests on the clean annuli.
The two sums for the wall failures and the successful exits have
already been paid. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec

def missing (r : Run) (j : ℕ) (p : Period) (b : Record) (x : b.Space) (Y : Cloud)
    (u : ℕ × Plane) :=
  x ∉ wallHit r j p b u.1 u.2 ∧ ¬discSuccess r u.1 p Y u.2

def feeAt (r : Run) (j : ℕ) (p : Period) (b : Record) (x : b.Space) (Y : Cloud)
    (u : ℕ × Plane) :=
  if missing r j p b x Y u then 5*r.a.c₂*r.a.β else -(3*r.a.c₂*r.a.β)

lemma fee_sum {r : Run} {j : ℕ} {p : Period} {b : Record} {x : b.Space} {Y : Cloud}
    {H : Finset (ℕ × Plane)} (one : 1 ≤ r.a.c₂*r.a.β)
    (success : ∀ S ⊆ H, (∀ u ∈ S, discSuccess r u.1 p Y u.2) →
      S.card * (8*r.a.c₂*r.a.β) ≤ exits r j p Y) :
    4*r.a.c₂*r.a.β*H.card + H.card - exits r j p Y -
      (flagged r j p b H x).card * (8*r.a.c₂*r.a.β) ≤ ∑ u ∈ H, feeAt r j p b x Y u := by
  let S := H.filter fun u => discSuccess r u.1 p Y u.2
  let F := flagged r j p b H x
  let A := 8*r.a.c₂*r.a.β
  have point (u) (hu : u ∈ H) :
      4*r.a.c₂*r.a.β+1 ≤ feeAt r j p b x Y u +
        (if u ∈ F then A else 0) + (if u ∈ S then A else 0) := by
    by_cases h : x ∈ wallHit r j p b u.1 u.2 <;> by_cases e : discSuccess r u.1 p Y u.2 <;>
      simp [feeAt,missing,F,flagged,S,hu,A,h,e] <;> linarith only [one]
  have total := sum_le_sum point
  have FS : F ⊆ H := filter_subset _ _
  have SS : S ⊆ H := filter_subset _ _
  have e (T : Finset (ℕ × Plane)) (sub : T ⊆ H) :
      (∑ u ∈ H, if u ∈ T then A else 0) = T.card*A := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,e F FS,e S SS] at total
  have out := success S SS (fun _ h => (mem_filter.mp h).2)
  unfold A F at total
  linarith only [total,out]

theorem annular_deficit : Uniform D fun r B => ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧ ∃ N, Hierarchy p (step r j) (active r j p X) N ∧
    let γ := precision r.a
    let b := B.encode γ j p X
    let H := allRings r j p X N
    ∀ (ι : Type) [Fintype ι] (S : ι → Set b.Space), (∀ i, MeasurableSet (S i)) →
    (∀ x ∈ B.piece r γ j p b, ∃ i, x ∈ S i) →
    ∀ t : ι → ℝ, (∑ i, exp (-t i)) ≤ 1 →
    ∃ i Q, OnPiece B r γ j p b Q ∧ (∀ᵐ x ∂Q, x ∈ S i) ∧
      ∃ x ∈ S i, ∃ Y, r.admissible j p Y ∧ B.encode γ j p Y = {b with lift := x} ∧
        r.a.β*r.a.geometryBound⁻¹/4 * lossAt r j p (b.placed p (∫ z, z ∂Q)) <
          t i + ∑ u ∈ H, feeAt r j p b x Y u := by
  intro w
  filter_upwards [wall_flags w,successful_exit w,exit_tuning w,Vib.free_uniform w]
    with a flags pay tune fe
  intro num v cold U hu j inp fail
  obtain ⟨p,X,hx,N,net,large⟩ := flags num v cold U hu j inp fail
  refine ⟨p,X,hx,N,net,?_⟩
  intro γ b H ι _ S ms cover t small
  obtain ⟨i,Q,onP,supp,x,mx,Y,hy,eq,less⟩ := large ι S ms cover t small
  refine ⟨i,Q,onP,supp,x,mx,Y,hy,eq,?_⟩
  have sp := (fe num v cold U hu j inp).2
  have cap := fee_sum (b := b) (x := x) tune.2.2.2
    (pay num v cold U hu j sp p X hx N Y)
  simp only [testReserve,Nat.cast_zero,mul_zero,sub_zero,← all_rings_card] at less
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl cap)
  dsimp only [H,b,γ] at *
  linarith only [less]

end Orient.Rec
