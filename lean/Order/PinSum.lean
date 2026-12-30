import Orient.Rec.Fibre.PinOrder

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def chargeAt (r : Run) (j : ℕ) (p : Period) (X : Cloud) (x : Plane) :=
  ∑ y ∈ (selections r j p X).filter (·.1 = x), (1+(y.2:ℝ))

theorem pin_sum (r : Run) (j : ℕ) (p : Period) (X : Cloud) (γ : ℝ) (d : ℕ) :
    let K := fixed r j p X
    ∑ i : Fin K.card, chargeAt r j p X (pin p (r.a.M j) K i) ≤
      2*(encode r γ j p X).W d := by
  intro K
  have inj : Function.Injective (pin p (r.a.M j) K) :=
    Function.Injective.of_comp (key_pin p (r.a.M j) K).injective
  calc
    _ = ∑ x ∈ K, chargeAt r j p X x := by
      rw [← Finset.sum_image (f := chargeAt r j p X) inj.injOn, pins]
    _ = ∑ y ∈ selections r j p X, (1 + (y.2 : ℝ)) :=
      Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := K)
        (fun _ hy => selected_fixed hy) (fun y => 1 + (y.2 : ℝ))
    _ ≤ _ := by
      change _ ≤ 2 * ((d : ℝ) + ∑ y ∈ selections r j p X, (1 + Real.log (2 ^ y.2)))
      rw [mul_add, Finset.mul_sum]
      refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum ?_)
      intro y _
      rw [Real.log_pow]
      nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) y.2]

end Orient.Rec.Fibre
