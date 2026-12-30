import Order.PairScale

noncomputable section
open LJ Finset
namespace Orient.Vib.Mod
open Concrete FinVol

theorem pair_origin {a : Params} {x : ℝ} (m : Margin a x) (M : ℕ) (s : ℝ) :
    pairs a x s (0 : Field M) = 0 ∧ fderiv ℝ (pairs a x s (M := M)) 0 = 0 := by
  let F := pairs a x s (M := M)
  let D := fderiv ℝ F 0
  have constant (v : Plane) : F (fun _ => v) = 0 := by
    have zero (i : Sites M) (w : Lattice) : relative i (fun _ => v) w = 0 := by
      rw [relative, reindex (Nat.zero_lt_of_lt i.1.isLt), sub_self]
    have pair0 (z) : pair a z 0 = 0 := by simp [pair]
    simp only [F, pairs, zero, pair0, sum_const_zero, zero_div]
  refine ⟨constant 0, ?_⟩
  have invariant (hm : 0 < M) (w : Lattice) (u : Field M) : F (move hm w u) = F u := by
    unfold F pairs relative
    simp only [shifted, show ∀ i, move hm w u i = u (translation hm w i) from fun _ => rfl]
    exact Fintype.sum_equiv (translation hm w) _ _ (fun _ => rfl)
  have along (u : Field M) : D u = deriv (fun t : ℝ => F (t • u)) 0 := by
    have smooth : ContDiffAt ℝ 2 F 0 := (pairs_smooth m s).contDiffAt
    simpa only [zero_add] using (Line.along smooth u).first.deriv.symm
  have same (i j : Sites M) (v : Plane) : D (atom i v) = D (atom j v) := by
    have hm := Nat.zero_lt_of_lt i.1.isLt
    obtain ⟨w, hw⟩ := transitive hm i j
    have translate (t : ℝ) : move hm w (t • atom j v) = t • atom i v := by
      ext1 k
      simp only [move, Function.comp_apply, Pi.smul_apply, atom, ← hw, Equiv.apply_eq_iff_eq]
    rw [along, along]
    exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => by rw [← translate, invariant])
  have single (i : Sites M) (v : Plane) : D (atom i v) = 0 := by
    have total : D (fun _ => v) = 0 := by
      rw [along, show (fun t : ℝ => F (t • fun _ => v)) = fun _ => 0 from
        funext fun t => constant (t • v), deriv_const]
    rw [← sum_atom (fun _ : Sites M => v), map_sum] at total
    simp_rw [fun j => same j i v] at total
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at total
    have hm := Nat.zero_lt_of_lt i.1.isLt
    exact (mul_eq_zero.mp total).resolve_left (by positivity)
  apply ContinuousLinearMap.ext
  intro u
  change D u = 0
  rw [← sum_atom u, map_sum]
  exact sum_eq_zero fun i _ => single i _

end Orient.Vib.Mod
