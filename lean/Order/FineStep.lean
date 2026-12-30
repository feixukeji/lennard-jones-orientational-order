import Order.MeanComparison
import Order.ParentPatch
import Order.FineFibre

noncomputable section
open LJ Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

private lemma common_side {x y : ℝ} (hx : 10000 ≤ x) (hy : 10000 ≤ y)
    (xy : x ≤ 2*y) (yx : y ≤ 2*x) :
    let s := fineSide (min x y)
    (s:ℝ) ≤ min x y / 100 ∧ x ≤ 500*s ∧ y ≤ 500*s := by
  intro s
  have big := le_min hx hy
  have lo : min x y ≤ 200*(s:ℝ) := lower_side big
  refine ⟨upper_side big, ?_⟩
  rcases le_total x y with h | h
  · rw [min_eq_left h] at lo
    constructor <;> linarith
  · rw [min_eq_right h] at lo
    constructor <;> linarith

private lemma fine_to_square {x γ C e E : ℝ} {F H G : Plane × Plane}
    (hx : 0 ≤ x) (u : γ < 1) (le : C*e ≤ C*E)
    (fibre : x * ‖F-H‖ ≤ 2*γ) (comp : x * ‖H-G‖ ≤ 1000*(1+288*C*e)) :
    x * ‖F-G‖ ≤ 1002 + 288000*C*E := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub F H G) hx).trans ?_
  rw [mul_add]
  linarith only [fibre, comp, u, le]

private lemma compare_through {x y C E T : ℝ} {F G H : Plane × Plane}
    (hx : 0 ≤ x) (xy : x ≤ 2*y) (he : 0 ≤ C*E) (ht : 0 ≤ T)
    (a : x * ‖F-H‖ ≤ 1002 + 288000*C*E) (b : y * ‖G-H‖ ≤ 1002 + 288000*C*E) :
    x * ‖F-G‖ ≤ 10000 + 10*T + 1000000*C*E := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub F H G) hx).trans ?_
  rw [mul_add, norm_sub_rev H G]
  linarith only [a, b, ht, he, mul_le_mul_of_nonneg_right xy (norm_nonneg (G-H))]

theorem fine_step {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}
    {B : Book} {b : Record} {γ C : ℝ}
    (hc : 0 < C) (rig : Mesh.DiscreteRigidity C) (c : Context r j B)
    (mar : StarMargin r.a) (ha : r.a.analytic ≤ 1/1000)
    (hx : r.admissible j p X) (q : Q ∈ vertices r j p X)
    (nr : Q ≠ Code.root (vertices r j p X) p Q)
    (src : B.encode γ j p X = b) (g : 0 < γ) (u : γ < 1)
    (μ : Measure b.Space) (hμ : OnPiece B r γ j p b μ) :
    let A := parent (vertices r j p X) p Q
    side (r.a.M j) Q * ‖fine r j p X Q - fine r j p X A‖ ≤
      nodeFee r j p X (b.placed p (∫ z, z ∂μ)) C Q := by
  intro A
  have pr := c.pred p X hx
  have hs := (c.prec p X hx).small
  have d := c.disc γ p X hx
  have t := c.relative γ p X hx
  rw [src] at d t
  have hk : b.K = fixed r j p X := by rw [← src, c.enc]; rfl
  have : IsProbabilityMeasure μ := hμ.1
  let z := ∫ z, z ∂μ
  have rel : b.rel p r.a.ε b.lift z := Record.rel_mean hμ.2.1 (hμ.2.2.mono t)
  let L := side (r.a.M j)
  let s := fineSide (min (L Q) (L A))
  obtain ⟨ma, qa, aq⟩ := parent_near hx q nr (A := A) rfl
  have a : A ∈ vertices r j p X := (parent_step q nr).1.2.1
  have bigQ : 10000 ≤ L Q := c.ready.threshold.trans (vertex_reg q).2
  have bigA : 10000 ≤ L A := c.ready.threshold.trans (vertex_reg a).2
  obtain ⟨hi, loQ, loA⟩ := common_side bigQ bigA qa aq
  obtain ⟨v, vq, va, same⟩ := parent_patch c.ready hx pr hs q nr (B := A) rfl b z
  let G (U : Cell) := grad (current r j p X U b z) s v
  let E := ∑ U ∈ neighbours p (vertices r j p X) Q, localError r j p (b.placed p z) U
  have nn : 0 ≤ E := Finset.sum_nonneg fun _ _ => localError_nonneg ..
  -- Each leaf is compared to the same square at the conditional mean.
  have bound {U : Cell} (m : U ∈ vertices r j p X) (n : U ∈ neighbours p (vertices r j p X) Q)
      (hv : ‖triPoint 1 v - drawn r j p X U‖ ≤ 1.04*L U)
      (lo : L U ≤ 500*s) (up : (s:ℝ) ≤ L U/100) :
      L U * ‖fine r j p X U - G U‖ ≤ 1002 + 288000*C*E := by
    have fibre := fine_fibre c hx m src g μ hμ
    have comp := mean_compare hc rig c.ready hx pr hs m d hk rel mar ha v hv s lo up
    have le : localError r j p (b.placed p z) U ≤ E :=
      Finset.single_le_sum (f := localError r j p (b.placed p z)) (fun _ _ => localError_nonneg ..) n
    have pos : 0 ≤ L U := by unfold L side; positivity
    exact fine_to_square pos u (mul_le_mul_of_nonneg_left le hc.le) fibre comp
  have qcost := bound q (self_neighbour p q) vq loQ
    (hi.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
  have acost := bound a ma va loA
    (hi.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  have eq : G Q = G A := same s hi
  rw [eq] at qcost
  exact compare_through (by linarith only [bigQ] : 0 ≤ L Q) qa (mul_nonneg hc.le nn)
    (by linarith only [c.ready.threshold] : 0 ≤ Code.threshold r.a) qcost acost

end Orient.Rec.Fibre
