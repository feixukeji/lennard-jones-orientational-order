import Order.RingLabels
import Orient.Rec.Fibre.ContrastEvents

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code Vib.Pinned

variable {r : Run} {j : ℕ} {p : Period} {b : Record}

lemma contrast_meas (d : TestIndex b (r.a.topBit j)) :
    Measurable (contrastAt r j p b d) := by
  let Y := testSource r p b d.1 d.2.1.val
  have pos : Fibre.PatchM fun x : b.Space => moved p b x ∘ Y := by
    intro v
    simp only [moved,Function.comp_apply]
    split
    · exact measurable_const.add ((measurable_pi_apply _).sub_const _)
    exact measurable_const
  exact (measurable_const.mul (Fibre.frobM (Fibre.testM pos (List.get_mem _ d.2.2)))).div_const _

lemma wall_event (i : ℕ) (c : Plane) : MeasurableSet (wallHit r j p b i c) := by
  apply Fibre.Event.ex
  intro d
  exact (Fibre.Event.const _).and (measurableSet_lt measurable_const (contrast_meas d))

lemma wall_index (a : Params) (U : Correction) (j : ℕ) (p : Period) (b : Record)
    (y : b.Space) :
    let r := D.run a U
    let L := (D.book a U).walls r j p b y
    let I := testsAt r j p b y
    ∀ S : Finset (TestIndex b (r.a.topBit j)), S ⊆ I →
    ∃ skip : Finset (Fin L.length), skip.card = S.card ∧
      (∀ x, (∑ i ∈ skip, (L.get i x).toReal) =
        ∑ d ∈ S, (testFee r j p b d x).toReal) ∧
      (∀ x, (∀ i : Fin L.length, L.get i x ≠ ⊤) →
        ∀ d ∈ S, contrastAt r j p b d x < 1) := by
  intro r L I S sub
  obtain ⟨e,eq⟩ := list_equiv_sum L I (testFee r j p b) (wall_catalogue a U j p b y)
  let g (i : Fin L.length) := (e i).val
  let skip := univ.filter fun i => g i ∈ S
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have onto : skip.image g = S := by
    ext d
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    obtain ⟨i,hi⟩ := e.surjective ⟨d,sub h⟩
    have gi : g i = d := congrArg Subtype.val hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,gi.symm ▸ h⟩,gi⟩
  refine ⟨skip,(card_image_of_injective skip inj).symm.trans (congrArg Finset.card onto),?_,?_⟩
  · intro x
    rw [← onto,sum_image inj.injOn]
    exact sum_congr rfl fun i _ => by rw [eq]
  intro x finite d hd
  obtain ⟨i,hi⟩ := e.surjective ⟨d,sub hd⟩
  have h := finite i
  rw [eq,hi] at h
  change wall (contrastAt r j p b d x) ≠ ⊤ at h
  by_contra! large
  exact h (by unfold wall; rw [ite_eq_right (by linarith),ite_eq_right (not_lt.mpr large)])

end Orient.Rec
