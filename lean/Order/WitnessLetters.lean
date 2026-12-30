import Orient.Rec.Fibre.Shared

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def letters (S : Finset ℕ) : Finset Evidence :=
  S ×ˢ Finset.range 61 ×ˢ Finset.range 5 ×ˢ Finset.univ

variable {r : Run} {j k : ℕ} {p : Period} {X : Cloud} {x : Plane}

private lemma tests_length_le (s : ℕ) : (tests s).length ≤ 60 := by
  by_cases hs : s = 1 <;> simp [tests, hs, List.map_const']

theorem witness_letter (R : Ready r j) (hx : r.admissible j p X)
    (m : (x,k) ∈ selections r j p X) (S : Finset ℕ)
    (labels : ∀ y ∈ X.image Prod.fst, sepDist p y x ≤ 3*r.spacing j →
      first p (entries r j p X) y ∈ S) :
    witness r j p X x k ∈ letters S := by
  let P := observed r j p X x k
  have f : Frame (support p X) (spacingAt r j k) (2^k) P := observed_frame R hx m
  have i : (1,0) ∈ ball (4*2^k+1) := in_ball.mpr (by change 1 ≤ 4*2^k+1; omega)
  obtain ⟨u,hu,eu⟩ := support_wrap (f.mem _ i)
  have fr := R.frozen hx k
  have base : P 0 = x := (selected_data R hx m).1.1
  have len := first_len fr.positive f
  rw [base] at len
  have mx : x ∈ p.domain := fixed_domain hx (selected_fixed m)
  have near := p.sep_le_norm (P (1,0)) x
  rw [← p.sep_wrap, p.wrap_eq mx] at near
  have lab := labels _ (Finset.mem_image.mpr ⟨u,hu,eu⟩)
    (near.trans (len.trans (by linarith [fr.bounds.2, fr.pos])))
  simp only [letters, witness, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  exact ⟨lab, Nat.lt_succ_of_le (List.findIdx_le_length.trans (tests_length_le _)),
    Nat.lt_succ_of_le List.findIdx_le_length⟩

end Orient.Rec.Fibre
