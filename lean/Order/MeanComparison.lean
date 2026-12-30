import Order.MeanStrain
import Order.TreeCapacity

/-! FJM comparison on one leaf. The comparison square can start at a
vertex of the subdivision, and can have the smaller of the two scales.
Its orientation and origin are those of the developed chart. -/
noncomputable section
open LJ Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q A : Cell}
  {B : Book} {γ C : ℝ} {b : Record} {z : b.Space}

lemma upper_side {u : ℝ} (hu : 10000 ≤ u) : (fineSide u:ℝ) ≤ u/100 :=
  Nat.floor_le (by linarith)

lemma lower_side {u : ℝ} (hu : 10000 ≤ u) : u ≤ 200*(fineSide u:ℝ) := by
  unfold fineSide
  linarith [Nat.lt_floor_add_one (u/100)]

lemma parent_near (hx : r.admissible j p X) (q : Q ∈ vertices r j p X)
    (nr : Q ≠ Code.root (vertices r j p X) p Q) (eq : A = parent (vertices r j p X) p Q) :
    let u := side (r.a.M j) Q
    let t := side (r.a.M j) A
    A ∈ neighbours p (vertices r j p X) Q ∧ u ≤ 2*t ∧ t ≤ 2*u := by
  have e : edge (vertices r j p X) p Q A := eq.symm ▸ (parent_step q nr).1
  have h : sepDist p (ctr p Q) (ctr p A) ≤ 2*(width p Q+width p A) := by
    have a := edge_distance e
    obtain ⟨i,hi⟩ := offset_period p Q A
    rw [hi] at a
    rw [← p.sep_shift (ctr p Q) (ctr p A) i 0,p.shift_zero,add_zero]
    refine ((p.sep_le_norm _ _).trans a).trans ?_
    exact le_mul_of_one_le_left (add_nonneg (width_pos _ _).le (width_pos _ _).le) (by norm_num)
  exact ⟨Finset.mem_filter.mpr ⟨e.2.1,h⟩,
    comparable_sides hx (vertex_reg q) (vertex_reg e.2.1).1 (by rwa [p.sep_symm,add_comm (width p A)]),
    comparable_sides hx (vertex_reg e.2.1) (vertex_reg q).1 h⟩

theorem mean_compare (hc : 0 < C) (rig : Mesh.DiscreteRigidity C)
    (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (d : Discrete r j B γ p X b) (hk : b.K = fixed r j p X)
    (rel : b.rel p r.a.ε b.lift z) (mar : StarMargin r.a) (ha : r.a.analytic ≤ 1/1000)
    (v : Lattice) (bound : ‖triPoint 1 v-drawn r j p X Q‖ ≤ 1.04*side (r.a.M j) Q)
    (s : ℕ) (lo : side (r.a.M j) Q ≤ 500*s) (hi : (s:ℝ) ≤ side (r.a.M j) Q/100) :
    let P := current r j p X Q b z
    let u := side (r.a.M j) Q
    u * ‖grad P (fineSide u) (origin r j p X Q)-grad P s v‖ ≤
      1000*(1+288*C*localError r j p (b.placed p z) Q) := by
  intro P u
  have big : 10000 ≤ u := R.threshold.trans (vertex_reg q).2
  have h := lower_side big
  have pos : 0 < fineSide u := Nat.pos_of_ne_zero fun e => by
    rw [e,Nat.cast_zero] at h; linarith
  obtain ⟨a,n,hn,f,g,m⟩ := Mesh.enclosing_square big pos (upper_side big) hi
    (origin_dist r j p X Q) bound
  exact Mesh.gradient_pair hc rig (localError_nonneg ..) (spacing_pos hx)
    (R.spacing.trans (Vib.spacing_le_one (hn := Concrete.hn _) r.a.w.hm)) (by linarith : 0 < u)
    f g hn (by linarith) lo P (square_strain R hx pr hs q d hk rel mar ha m)

def nodeFee (r : Run) (j : ℕ) (p : Period) (X Y : Cloud) (C : ℝ) (Q : Cell) :=
  10000 + 10*Code.threshold r.a +
    1000000*C * ∑ A ∈ neighbours p (vertices r j p X) Q, localError r j p Y A

lemma neighbours_symm (V : Finset Cell) (p : Period) (Q A : Cell) (q : Q ∈ V)
    (m : A ∈ neighbours p V Q) : Q ∈ neighbours p V A := by
  refine Finset.mem_filter.mpr ⟨q,?_⟩
  rw [p.sep_symm,add_comm (width p A)]
  exact (Finset.mem_filter.mp m).2

lemma self_neighbour {V : Finset Cell} (p : Period) (q : Q ∈ V) :
    Q ∈ neighbours p V Q :=
  Finset.mem_filter.mpr ⟨q,by rw [p.sep_self]; linarith [width_pos p Q]⟩

lemma near_sum (hx : r.admissible j p X) (Y : Cloud) :
    let V := vertices r j p X
    (∑ Q ∈ V, ∑ A ∈ neighbours p V Q, localError r j p Y A) ≤
      (3*31^2:ℝ)^2*deviation p (r.spacing j) r.a.analytic Y := by
  intro V
  let E := localError r j p Y
  have h (Q) (q : Q ∈ V) :
      (∑ A ∈ neighbours p V Q, E A) ≤ ∑ A ∈ V, if Q ∈ neighbours p V A then E A else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun A m => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp m).1,neighbours_symm V p Q A q m⟩)
        (fun _ _ _ => localError_nonneg ..)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_comm,pow_two,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (localError_total hx Y) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun A m => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (localError_nonneg ..)
  have sub : V.filter (· ∈ neighbours p V A) ⊆ neighbours p V A :=
    fun _ h => (Finset.mem_filter.mp h).2
  exact_mod_cast (Finset.card_le_card sub).trans (neighbours_card hx m)

end Orient.Rec.Fibre
