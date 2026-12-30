import Order.GraphDrive

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q B : ℝ}
  (G : Net b p y l q) {a : Params}

theorem end_charge (mar : Margin a l) {v : Lattice} (hv : v ≠ 0) (hb : 0 < B)
    (hess : ∀ x d, |Mod.D₂ (pair a (triPoint l v)) x d d| ≤ B/‖pt v‖^8*‖d‖^2)
    (J : Finset G.Sites) (z w : InputVec b) (i : Fin b.free) (test : singleSite i w)
    (unit : ‖w‖ ≤ 1) :
    (G.rootDrive a J v z w)^2 ≤
      (B/‖pt v‖^8)^2 * ∑ s ∈ G.ends i v, ‖G.sampleMap false s v z‖^2 := by
  let A := B/‖pt v‖^8
  let F (s : G.Sites) := fderiv ℝ (G.pairTerm a s v) z w
  let D := J ∩ G.ends i v
  have size : (D.card:ℝ) ≤ 12 :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (G.ends_card i v)
  have restrict : ∑ s ∈ J, F s = ∑ s ∈ D, F s := by
    symm
    refine sum_subset inter_subset_left fun s hs out => ?_
    have miss : s ∉ G.ends i v := fun h => out (mem_inter.mpr ⟨hs,h⟩)
    unfold F
    rw [G.pair_deriv mar s hv, G.sample_off test miss, map_zero]
  have ha : 0 ≤ A := div_nonneg hb.le (by positivity)
  have each (s : G.Sites) : F s ^ 2 ≤ 4*A^2 * ‖G.sampleMap false s v z‖^2 := by
    have short : ‖G.sampleMap false s v w‖^2 ≤ 4 :=
      (G.sample_mass false s v w).trans (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (norm_nonneg _) unit))
    have force := Mod.pair_force mar (Mod.tri_le hv l) ha hess
      (G.sampleMap false s v z) (G.sampleMap false s v w)
    unfold F
    rw [G.pair_deriv mar s hv, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) force 2).trans ?_
    rw [mul_pow, mul_pow, mul_assoc (4:ℝ), mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left short (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let E := ∑ s ∈ G.ends i v, ‖G.sampleMap false s v z‖^2
  have nn : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have squares : (∑ s ∈ D, F s ^ 2) ≤ 4*A^2*E := by
    refine (sum_le_sum_of_subset_of_nonneg (show D ⊆ G.ends i v from inter_subset_right)
      (fun _ _ _ => sq_nonneg _)).trans ?_
    unfold E
    rw [mul_sum]
    exact sum_le_sum fun s _ => each s
  change ((∑ s ∈ J, F s)/12)^2 ≤ A^2*E
  rw [restrict, div_pow, div_le_iff₀ (by norm_num)]
  refine sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul size squares
    (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans ?_)
  linarith only [mul_nonneg (sq_nonneg A) nn]

end Orient.Vib.Pinned.Net
