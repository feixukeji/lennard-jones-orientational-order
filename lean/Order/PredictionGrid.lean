import Orient.Rec.Fibre.Small

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def predGrid (a : Params) :=
  let n := ⌈24/prec a⌉₊+1
  Concrete.box n ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)

def increment (a : Params) (u : ℝ) (d : Lattice × ℤ) (ref : Plane) :=
  (d.1 - Code.round (prec a*u) ref,d.2)

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

private lemma predict_centre_dist {d : Lattice × ℤ} {v : Plane → Lattice}
    (hx : r.admissible j p X) (hs : prec r.a ≤ 1/1000)
    (pred : predicts r j p Q (support p X) d v)
    {x : Plane} (mx : x ∈ localSet p Q (support p X)) :
    dist (triPoint 1 (v x)) (predict r.a (side (r.a.M j) Q) d 0) ≤ 7*side (r.a.M j) Q := by
  let u := side (r.a.M j) Q
  let P := predict r.a u d
  let y := (r.spacing j)⁻¹ • (x-ctr p Q)
  have he : dist (triPoint 1 (v x)) (P y) ≤ 10*prec r.a*u := by
    rw [dist_eq_norm]
    exact pred.2.2.1 x mx
  have hd : dist (P y) (P 0) ≤ 6*u := by
    simp only [P, predict, dist_eq_norm, add_sub_add_left_eq_sub, map_zero, sub_zero,
      LinearIsometryEquiv.norm_map]
    exact local_dist hx mx
  refine (dist_triangle _ (P y) _).trans ((add_le_add he hd).trans ?_)
  have hu : 0 ≤ u := by unfold u side; positivity
  change 10*prec r.a*u + 6*u ≤ 7*u
  linarith [mul_le_mul_of_nonneg_right hs hu]

private lemma increment_of_dist {a : Params} {u : ℝ} {d : Lattice × ℤ} {ref : Plane}
    (hp : 0 < prec a) (hs : prec a ≤ 1/1000) (hu : 0 < u)
    (ha : |(d.2:ℝ)*prec a| ≤ 7) (h : ‖predict a u d 0 - ref‖ ≤ 21*u) :
    increment a u d ref ∈ predGrid a := by
  let z := Code.round (prec a*u) ref
  let b : Plane := (prec a*u) • !₂[(z.1:ℝ),(z.2:ℝ)]
  have hd := mul_pos hp hu
  have hb : ‖ref-b‖ ≤ 2*(prec a*u) := transl_grid hd ref
  have hw : ‖predict a u d 0 - b‖ ≤ 24*u := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ref _).trans ((add_le_add h hb).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hs hu.le]
  have eq : Code.round (prec a*u) (predict a u d 0 - b) = d.1 - z := by
    have e (i k : ℤ) : ⌊(prec a*u*i - prec a*u*k)/(prec a*u)⌋ = i-k := by
      rw [← mul_sub, mul_div_cancel_left₀ _ hd.ne', ← Int.cast_sub, Int.floor_intCast]
    apply Prod.ext <;> simp [Code.round, predict, b, e]
  have g := round_bounded hd hw
  rw [eq, mul_div_mul_right _ _ hu.ne'] at g
  refine Finset.mem_product.mpr ⟨g,?_⟩
  rw [abs_mul, abs_of_pos hp] at ha
  have hθ : |(d.2:ℝ)| ≤ 24/prec a := (le_div_iff₀ hp).mpr (by linarith)
  have hθ' : |(d.2:ℝ)| ≤ (⌈24/prec a⌉₊+1:ℝ) := by linarith [Nat.le_ceil (24/prec a)]
  obtain ⟨lo,hi⟩ := abs_le.mp hθ'
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

theorem increment_mem (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) (m : Q ∈ vertices r j p X)
    (hu : 1 ≤ side (r.a.M j) Q)
    (hb : Q ≠ root (vertices r j p X) p Q →
      side (r.a.M j) (parent (vertices r j p X) p Q) ≤ 2 * side (r.a.M j) Q) :
    let V := vertices r j p X
    let B := parent V p Q
    let ref := if Q = root V p Q then 0 else
      predict r.a (side (r.a.M j) B) (prediction r j p B X) 0
    increment r.a (side (r.a.M j) Q) (prediction r j p Q X) ref ∈ predGrid r.a := by
  intro V B ref
  have hu₀ : 0 < side (r.a.M j) Q := by linarith
  refine increment_of_dist hp hs hu₀ (pr.2 Q m).1.2.1 ?_
  unfold ref
  split
  next h =>
    rw [sub_zero]
    refine ((pr.2 Q m).2 h).trans ?_
    linarith [mul_le_mul_of_nonneg_right hs hu₀.le]
  next h =>
    have mb : B ∈ V := (parent_step m h).1.2.1
    obtain ⟨x,mx⟩ := (pr.1 Q m h).1
    have a := predict_centre_dist hx hs (pr.2 Q m).1 mx.1
    have b := predict_centre_dist hx hs (pr.2 B mb).1 mx.2
    rw [(pr.1 Q m h).2 x mx] at a
    unfold prediction
    rw [← dist_eq_norm]
    refine (dist_triangle_left _ _ _).trans ((add_le_add a b).trans ?_)
    have hB : side (r.a.M j) B ≤ 2*side (r.a.M j) Q := hb h
    linarith

end Orient.Rec.Fibre
