import Order.WallMotion

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma chart_center (s : G.Sites) {N : ℕ} (h : G.chartAt s N) {x v : Lattice}
    (hx : hex x ≤ N) (hv : hex (x+v) ≤ N) (u : b.Space) :
    G.diff false u (move G.frame x s) v =
      G.readPatch s u (x+v) - G.readPatch s u x := by
  have step := (h.1 x (x+v) hx hv).1
  rw [add_sub_cancel_left] at step
  rw [G.diff_eq, step]
  rfl

lemma chart_rotated (s : G.Sites) {N : ℕ} (h : G.chartAt s N) {x v : Lattice}
    (hv : hex x + hex v ≤ N) (a : Fin 6) (u : b.Space) :
    G.diff false u (G.oriented s (x,a)) v =
      (symmetry a false).Q.symm (G.diff false u (move G.frame x s) (turn a false v)) := by
  have inside : hex (x+turn a false v) ≤ N :=
    (Rec.Fibre.hex_add _ _).trans (by rwa [Rec.Fibre.turn_hex])
  apply (symmetry a false).Q.injective
  rw [LinearIsometryEquiv.apply_symm_apply, G.sample_turn h u x v a hv,
    G.chart_center s h (by omega) inside u]

lemma chart_shifted (s : G.Sites) {N : ℕ} (h : G.chartAt s N) {x v : Lattice}
    (hv : hex x + hex v ≤ N) (a : Fin 6) :
    offset G.frame (G.oriented s (x,a)) v =
      offset G.frame s (x+turn a false v)-offset G.frame s x := by
  let r (j : ℕ) := x + turn a false (pointAt v j)
  have first : r 0 = x := by simp [r, start]
  have last : r (hex v) = x+turn a false v := by simp only [r, finish]
  have next (j : ℕ) : r (j+1) = r j + eu (a+pathDir v j) := by
    simp only [r, increment, Rec.Fibre.turn_add, Rec.Fibre.turn_eu, add_assoc]
  have inside (j : ℕ) (hj : j ≤ hex v) : hex (r j) ≤ N := by
    have bound : hex (r j) ≤ hex x + j := by
      induction j with
      | zero => rw [first, add_zero]
      | succ j ih =>
        rw [next]
        refine (Rec.Fibre.hex_add _ _).trans ?_
        rw [Rigid.hex_one.mpr ⟨a+pathDir v j, rfl⟩]
        omega
    exact bound.trans ((Nat.add_le_add_left hj _).trans hv)
  have single (t : G.Sites) (k : Fin 6) :
      offset G.frame t (eu k) = vector G.fans (adjust G.ext.layout k t) := by
    have len : hex (eu k) = 1 := Rigid.hex_one.mpr ⟨k, rfl⟩
    have dir : pathDir (eu k) 0 = k := by
      apply Rec.Fibre.eu_inj
      simpa only [len, pointAt, sum_range_one] using finish (eu k)
    rw [offset, len, sum_range_one, dir]
    rfl
  have step (j : ℕ) (hj : j < hex v) :
      stride G.frame (a+pathDir v j) (move G.frame (r j) s) = move G.frame (r (j+1)) s ∧
      vector G.fans (adjust G.ext.layout (a+pathDir v j) (move G.frame (r j) s)) =
        offset G.frame s (r (j+1)) - offset G.frame s (r j) := by
    have delta : r (j+1) - r j = eu (a+pathDir v j) := by rw [next, add_sub_cancel_left]
    have link := h.1 (r j) (r (j+1)) (inside j hj.le) (inside (j+1) hj)
    rwa [delta, stride_single, single] at link
  have follow (j : ℕ) (hj : j ≤ hex v) :
      steps G.frame v j (G.oriented s (x,a)) = adjust G.ext.layout a (move G.frame (r j) s) := by
    induction j with
    | zero => rw [first]; rfl
    | succ j ih =>
      rw [steps, Equiv.trans_apply, ih (Nat.le_of_succ_le hj), stride_turn, (step j hj).1]
  have each (j) (hj : j ∈ range (hex v)) :
      vector G.fans (adjust G.ext.layout (pathDir v j) (steps G.frame v j (G.oriented s (x,a)))) =
        offset G.frame s (r (j+1)) - offset G.frame s (r j) := by
    have lt := mem_range.mp hj
    rw [follow j lt.le, ← (step j lt).2]
    apply congrArg (vector G.fans)
    exact Prod.ext rfl (add_assoc _ _ _)
  rw [offset, sum_congr rfl each, sum_range_sub (fun j => offset G.frame s (r j)), last, first]

end Orient.Vib.Pinned.Net
