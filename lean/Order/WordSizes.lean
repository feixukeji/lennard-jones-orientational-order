import Order.Coding
import Orient.Rec.Agreement

noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem word_sizes {r : Run} {j : ℕ} {p : Period} {γ : ℝ} {X Y : Cloud}
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (ox : AtlasOK r j p X) (oy : AtlasOK r j p Y)
    (eq : word r γ j p X = word r γ j p Y) :
    (encode r γ j p X).fixed = (encode r γ j p Y).fixed ∧
    (encode r γ j p X).free = (encode r γ j p Y).free := by
  have hs : signature r γ j p X = signature r γ j p Y :=
    (word_decode hx hy ⟨[],by simpa using eq⟩).2.2
  have e := Encodable.encode_injective hs
  have hm : marks r j p X = marks r j p Y := congrArg (fun t => t.2.1) e
  have hl : labelSet r j p X = labelSet r j p Y := congrArg (fun t => t.2.2.1) e
  have count (Z : Cloud) : (marks r j p Z).card = (fixed r j p Z).card := by
    rw [marks,card_image_of_injective _ (fun _ _ h => Fin.ext (congrArg Prod.fst h)),
      card_univ,Fintype.card_fin]
  have labels := free_labels ox
  rw [hl,hm,← free_labels oy] at labels
  exact ⟨(count X).symm.trans ((congrArg Finset.card hm).trans (count Y)),
    congrArg Finset.card labels⟩

theorem same_word_pins {r : Run} {j : ℕ} {p : Period} {γ : ℝ} {X Y : Cloud}
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (eq : word r γ j p X = word r γ j p Y) (hi : r.spacing j ≤ 1) :
    ∀ x ∈ fixed r j p Y, ∃ y ∈ fixed r j p X, ‖x-y‖ ≤ 2 := by
  have hs : signature r γ j p X = signature r γ j p Y :=
    (word_decode hx hy ⟨[],by simpa using eq⟩).2.2
  let n := 2^Nat.clog 2 (r.a.M j)
  have cells := tree_decode hs (Nat.clog 2 (r.a.M j)) le_rfl
  intro x h
  have hit := mem_image_of_mem (Record.cellIndex p n) h
  rw [← cells] at hit
  obtain ⟨y,hy,cell⟩ := mem_image.mp hit
  have hn : 0 < n := by unfold n; positivity
  have size : p.L ≤ (n:ℝ) := by
    rw [hx.1]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hi).trans
      (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
  exact ⟨y,hy,(p.same_cell hn cell.symm).trans
    (mul_le_of_le_one_right (by norm_num) ((div_le_one (Nat.cast_pos.mpr hn)).mpr size))⟩

end Orient.Rec
