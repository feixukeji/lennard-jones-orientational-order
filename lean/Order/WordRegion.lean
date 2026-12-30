import Order.WordSizes
import Order.SortedPins

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {γ : ℝ}

def wordPins (r : Run) (j : ℕ) (p : Period) (X : Cloud) (γ : ℝ) {k : ℕ}
    (v : Fin k → Plane) :=
  ∃ Y : Cloud, r.admissible j p Y ∧ word r γ j p X = word r γ j p Y ∧
    ∃ h : (fixed r j p Y).card = k, ∀ i, v (i.cast h) = pin p (r.a.M j) (fixed r j p Y) i

lemma word_region (hx : r.admissible j p X) (hi : r.spacing j ≤ 1) {k : ℕ}
    {v : Fin k → Plane} (m : wordPins r j p X γ v) :
    v ∈ pinRegion p (r.a.M j) k (fixed r j p X) := by
  obtain ⟨Y,hy,eq,h,hv⟩ := m
  subst k
  have e : v = pin p (r.a.M j) (fixed r j p Y) := funext fun i => hv i
  rw [e]
  refine ⟨Fibre.key_pin _ _ _,fun i => same_word_pins hx hy eq hi _ ?_⟩
  have hit := mem_image_of_mem (pin p (r.a.M j) (fixed r j p Y)) (mem_univ i)
  rwa [pins] at hit

end Orient.Rec
