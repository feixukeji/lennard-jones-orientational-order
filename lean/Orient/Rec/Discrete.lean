import Order.Records

noncomputable section
open LJ Filter
namespace Orient.Rec

def Discrete (r : Run) (j : ℕ) (_B : Book) (_γ : ℝ) (p : Period) (X : Cloud) (b : Record) :=
  Selections r j p X b ∧ b.K = Finset.univ.image (fun i => p.wrap (b.pin i)) ∧
  (∀ i, b.pin i ∈ p.domain) ∧ b.fixed+b.free = X.card ∧
  b.placed p b.lift = X.image (fun x => (x.1,∅))

namespace Discrete
variable {r : Run} {j : ℕ} {B : Book} {γ : ℝ} {p : Period} {X : Cloud} {b : Record}
  (h : Discrete r j B γ p X b)
include h

lemma sel : Selections r j p X b := h.1
lemma pins : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)) := h.2.1
lemma domain (i) : b.pin i ∈ p.domain := h.2.2.1 i
lemma card : b.fixed + b.free = X.card := h.2.2.2.1
lemma placed : b.placed p b.lift = X.image (fun x => (x.1,∅)) := h.2.2.2.2
end Discrete

theorem discrete : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ p X, r.admissible j p X → Discrete r j B γ p X (B.encode γ j p X) := by
  intro w
  filter_upwards [records w] with a e
  intro ha v c U hu j sp γ p X hx
  obtain ⟨_,sel,_,_,pin,dom,card,pl,_⟩ := e ha v c U hu j sp γ p X hx
  exact ⟨sel,pin,dom,card,pl⟩

end Orient.Rec
