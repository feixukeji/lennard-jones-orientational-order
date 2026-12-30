import Order.MeshEdges
import Order.WedgeCharge
import Order.WedgeFlow

/-! Control a scalar field by two triangular meshes with a common last
row. The two tips are prescribed labels; all other samples use the same
nearest-label rule, including ties. -/
noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Wedge Concrete

variable {b : Record} {p : Period} {y : b.Space} {l r : ℝ} {a : Params}
    {E : Fin b.free → ℝ} {X : b.Label → ℝ}

lemma localSum_nn (he : ∀ i, 0 ≤ E i) (z : Plane) :
    0 ≤ localSum p y E z r :=
  sum_nonneg fun _ _ => by split; exact he _; exact le_rfl

def probe (p : Period) (y : b.Space) (X : b.Label → ℝ) (o i : b.Label)
    (x d u : Plane) (j k : ℕ) :=
  X (if j = 0 then i else sample p b y o (Wedge.grid x d u j k))

namespace Net
variable (G : Net b p y l a.analytic)

include G in
lemma probe_energy (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (he : ∀ i, 0 ≤ E i) (zero : ∀ i, X (.inl i) = 0)
    (localBound : ∀ i j, sepDist p (b.pos y j) (y i) < 4*l → (X j-X (.inr i))^2 ≤ E i)
    (o i : b.Label) {x z d u : Plane} {n : ℕ}
    (start : sepDist p (b.pos y i) x = 0)
    (hd : ‖d‖ ≤ l/8) (hu : ‖u‖ = ‖d‖)
    (sep : ∀ v w : ℕ × ℕ, v ≠ w →
      l/32 ≤ ‖Wedge.grid x d u v.1 v.2 - Wedge.grid x d u w.1 w.2‖)
    (span : 2*n*‖d‖ + ‖x-z‖ ≤ 10*p.L) (near : 2*n*‖d‖ + ‖x-z‖ + 2*l ≤ r) :
    ∑ w ∈ wedge n, stepCost (probe p y X o i x d u) w.1 w.2 ≤
      2*(53^2*261^2 * localSum p y E z r) := by
  let Y (w : ℕ × ℕ) := Wedge.grid x d u w.1 w.2
  have dist (w) (hw : w ∈ wedge n) : ‖Y w-z‖ ≤ 2*n*‖d‖ + ‖x-z‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add (grid_radius hu x hw) le_rfl)
  have charge := wedge_charge (y := y) hl low he Y z sep (fun w hw => (dist w hw).trans span)
    (fun w hw => (add_le_add (dist w hw) le_rfl).trans near)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left charge (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  rintro ⟨j,k⟩ h
  have close : Closest p b y (Wedge.grid x d u j k)
      (if j = 0 then i else sample p b y o (Wedge.grid x d u j k)) := by
    split
    next eq =>
      have hk : k = 0 := by have := (wedge_mem.mp h).2; omega
      rw [eq,hk,show Wedge.grid x d u 0 0 = x by simp [Wedge.grid]]
      exact closest_at p b y i x start
    exact sample_closest p b y o _
  obtain ⟨a₀,a₁⟩ := grid_steps hd hu x j k
  simp only [stepCost,probe,Nat.succ_ne_zero,ite_false,two_mul]
  exact add_le_add (G.mesh_step hl hq buf ok he zero localBound close
    (sample_closest p b y o _) a₀) (G.mesh_step hl hq buf ok he zero localBound close
    (sample_closest p b y o _) a₁)

include G in
lemma two_meshes (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (buf : 2 ≤ a.buffer) (ok : Buffered a p b y l)
    (he : ∀ i, 0 ≤ E i) (zero : ∀ i, X (.inl i) = 0)
    (localBound : ∀ i j, sepDist p (b.pos y j) (y i) < 4*l → (X j-X (.inr i))^2 ≤ E i)
    (i j : b.Label) {x z : Plane} (start : sepDist p (b.pos y i) x = 0)
    (stop : sepDist p (b.pos y j) z = 0) (large : l/2 ≤ ‖z-x‖)
    (small : ‖z-x‖ ≤ 3*p.L) (near : 3*‖z-x‖ + 2*l ≤ r) :
    (X j-X i)^2 ≤ 8*(1+log (10*‖z-x‖/l))*(53^2*261^2 * localSum p y E x r) := by
  obtain ⟨n,d,hn,bound,lo,hi,join,size⟩ := join_grid hl large
  let A := probe p y X i i x d (rotJ d)
  let B := probe p y X i j z (-d) (rotJ d)
  have equal : row A n = row B n := by
    simp only [row,A,B,probe,ite_eq_right (by omega : n ≠ 0),join]
  have ha := G.probe_energy hl low hq buf ok he zero localBound i i start hi
    (rotJ.norm_map d) (mesh_sep lo x) (z := x) (n := n)
    (by rw [sub_self,norm_zero]; linarith only [size,small,p.pos])
    (r := r) (by rw [sub_self,norm_zero]; linarith only [size,near,norm_nonneg (z-x)])
  have hb := G.probe_energy hl low hq buf ok he zero localBound i j stop
    (show ‖-d‖ ≤ l/8 by rwa [norm_neg]) (by rw [rotJ.norm_map,norm_neg]) (reverse_sep lo z)
    (z := x) (n := n) (by rw [norm_neg]; linarith only [size,small,p.pos])
    (r := r) (by rw [norm_neg]; linarith only [size,near])
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nn : 0 ≤ 1+log n := add_nonneg zero_le_one (log_nonneg np)
  have ea := (logarithmic A hn).trans (mul_le_mul_of_nonneg_left ha nn)
  have eb := (logarithmic B hn).trans (mul_le_mul_of_nonneg_left hb nn)
  rw [equal,show A 0 0 = X i from rfl] at ea
  rw [show B 0 0 = X j from rfl] at eb
  have c : 0 ≤ localSum p y E x r := localSum_nn he x
  refine le_trans (b := 8*(1+log n)*(53^2*261^2 * localSum p y E x r)) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (log_le_log (by positivity) bound)) (by norm_num)) (by positivity))
  linarith only [ea,eb,sq_nonneg (2*row B n - X i-X j)]

end Net
end Orient.Vib.Pinned
