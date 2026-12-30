import Order.CountMoves
import Order.MeanComparison
import Order.FineRoot

/-! Count both parts of the alphabet left over after fixing a layout.
All samples share the same forest, including its parent function. -/
noncomputable section
open LJ Set Filter Real
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j n : ℕ} {p : Period} {B : Book} {γ C : ℝ}

lemma capacity_bins {α : Type} (c : Context r j B) (g : 0 < γ) (u : γ < 1)
    (F : α → Cloud) (V : Finset Cell) (E : α → Cell → ℝ)
    (adm : ∀ x, r.admissible j p (F x)) (same : ∀ x, V = vertices r j p (F x))
    (base : ∀ x, ∀ Q ∈ V, 10*Code.threshold r.a ≤ E x Q)
    (step : ∀ x, ∀ Q ∈ V, Q ≠ Code.root V p Q →
      side (r.a.M j) Q * ‖fine r j p (F x) Q - fine r j p (F x) (parent V p Q)‖ ≤ E x Q)
    (bound : ∀ x, ∑ Q ∈ V, 4*(12+log (1/γ)+E x Q) ≤ C) :
    Capacity (fun x => fineBins r γ j p (F x)) (fun _ => C) := by
  by_cases ne : Nonempty α
  swap
  · intro S _
    rw [show S = ∅ from Finset.eq_empty_iff_forall_notMem.mpr (fun x _ => ne ⟨x⟩)]
    simp
  obtain ⟨z⟩ := ne
  have pos (Q) (q : Q ∈ V) : 0 < side (r.a.M j) Q := by
    rw [same z] at q
    exact (show (0:ℝ) < 10000 by norm_num).trans_le (c.ready.threshold.trans (vertex_reg q).2)
  have ratio (Q) (q : Q ∈ V) (nr : Q ≠ Code.root V p Q) :
      side (r.a.M j) Q ≤ 2*side (r.a.M j) (parent V p Q) := by
    rw [same z] at q nr ⊢
    exact (parent_near (adm z) q nr rfl).2.1
  have root (x) (Q) (q : Q ∈ V) (eq : Q = Code.root V p Q) :
      side (r.a.M j) Q * ‖fine r j p (F x) Q‖ ≤ E x Q := by
    refine le_trans ?_ (base _ _ q)
    rw [same x] at q eq
    exact fine_root c.ready (adm x) (c.pred _ _ (adm x)) (c.prec _ _ (adm x)).small q eq
  have h (x) : occupied r j p (F x) = V :=
    (occupied_eq c.ready (adm x) (c.pred _ _ (adm x)) (c.prec _ _ (adm x)).small).trans
      (same x).symm
  exact (Capacity.forest V p (side (r.a.M j)) γ g u.le pos ratio
    (fun x => fine r j p (F x)) E root step).weaken (by
      intro x y e
      unfold fineBins
      rwa [h,h]) bound

lemma extra_count (c : Context r j B) (g : 0 < γ) (u : γ < 1) (S : Finset Cloud)
    (adm : ∀ X ∈ S, affordable r B γ j p n X)
    (same : ∀ X ∈ S, ∀ Y ∈ S, outline r j p X = outline r j p Y)
    (inj : InjOn (extraData r γ j p) ↑S)
    (cap : Capacity (fun x : S => fineBins r γ j p x.val) (fun _ => C*n))
    (hg : 256*(128+C) ≤ r.a.geometryBound) (hc : 0 ≤ C) :
    (S.card:ℝ) ≤ 2^⌊r.a.geometryBound/64*n⌋₊ := by
  rcases S.eq_empty_or_nonempty with e|⟨Z,m⟩
  · rw [e,Finset.card_empty,Nat.cast_zero]; positivity
  have a := (adm _ m).1
  have h := c.prec _ _ a
  have labels := count_labels c.ready h.pos h.small g u S adm
    (fun X hx => ⟨c.atlas _ _ (adm X hx).1,c.pred _ _ (adm X hx).1⟩)
    (fun X hx Y hy => (Prod.mk.inj (Prod.mk.inj (same X hx Y hy)).1).1)
  have cost : Capacity (fun x : S => labelSet r j p x.val) (fun _ => 128*n) := by
    apply Capacity.bounded (S.image (labelSet r j p)) (fun x => Finset.mem_image_of_mem _ x.property)
    refine (Nat.cast_le.mpr labels).trans ?_
    push_cast
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_exp]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  refine binary_count hg (by linarith) (by exact_mod_cast ((adm _ m).size g u).1) ?_
  have t := cost.pair cap Finset.univ (fun x _ y _ e => Subtype.ext (inj x.property y.property e))
  simpa [add_mul] using t

lemma double_count {A G : ℝ} (hg : 0 ≤ G) (n : ℕ)
    (h : A ≤ 2^⌊G/64*n⌋₊ * 2^⌊G/64*n⌋₊) :
    A ≤ 2^⌊G/16*n⌋₊ := by
  rw [← pow_add] at h
  refine h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_floor ?_))
  push_cast
  linarith [Nat.floor_le (by positivity : 0 ≤ G/64*n),show 0 ≤ G*(n:ℝ) by positivity]

end Orient.Rec.Fibre
