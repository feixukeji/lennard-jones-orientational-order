import Order.GridScale

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def localError (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (Q : Cell) :=
  ∑ x ∈ Y, if sepDist p (ctr p Q) x.1 ≤ 2*width p Q then
    (if Good (r.spacing j) r.a.analytic (support p Y) x.1 then
      (sInf {v | Good (r.spacing j) v (support p Y) x.1})^2 else 0) else 0

theorem localError_total {r : Run} {j : ℕ} {p : Period} {X : Cloud}
    (hx : r.admissible j p X) (Y : Cloud) :
    ∑ Q ∈ vertices r j p X, localError r j p Y Q ≤
      (3*31^2:ℝ)*deviation p (r.spacing j) r.a.analytic Y := by
  let A (z : Plane) := (vertices r j p X).filter fun Q =>
    sepDist p (ctr p Q) z ≤ 2*width p Q
  have count (z : Plane) : (A z).card ≤ 3*31^2 := by
    rcases (A z).eq_empty_or_nonempty with e | ⟨Q,hQ⟩
    · simp [e]
    obtain ⟨q,dq⟩ := Finset.mem_filter.mp hQ
    refine (Finset.card_le_card ?_).trans (neighbours_card hx q)
    intro B hB
    obtain ⟨b,db⟩ := Finset.mem_filter.mp hB
    refine Finset.mem_filter.mpr ⟨b,(p.sep_triangle _ z _).trans ?_⟩
    rw [p.sep_symm z (ctr p B),mul_add]
    exact add_le_add dq db
  unfold localError deviation
  dsimp only [support]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast count x.1
  · positivity

end Orient.Rec.Fibre
