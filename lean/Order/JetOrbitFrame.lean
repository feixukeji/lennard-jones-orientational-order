import Order.StarWindow
import Order.BitLocal
import Orient.Rec.Fibre.Transport
import Orient.Swap.Loc.Full

/-! Compare a transported frame with the chart selected at the new root.
Only the values on the hexagon enter the star product and the wall tests. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Swap.Jet.Orbit
open Concrete
open Rec.Fibre (Frame fan in_ball step_mem zero_mem turn_mem)

variable {S D : Set Plane} {l τ : ℝ} {s k : ℕ} {x : Plane} {P Q : Patch}

lemma inner_mem {v : Lattice} (h : v ∈ Concrete.ball (4*s)) :
    v ∈ Concrete.ball (4*s+1) := in_ball.mpr (Nat.le_succ_of_le (in_ball.mp h))

private lemma factor_on (h : ∀ v ∈ Concrete.ball (4*s+1), P v = Q v) :
    factor S l τ s P = factor S l τ s Q := by
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [h _ (inner_mem hv), show (fun i => P (v+eu i)) = (fun i => Q (v+eu i)) from
    funext fun i => h _ (step_mem hv i)]

private lemma factor_turn (a : Fin 6) :
    factor S l τ s (P ∘ turn a false) = factor S l τ s P := by
  refine Finset.prod_bij (fun v _ => turn a false v) (fun _ h => (turn_mem _ _).mpr h)
    (fun _ _ _ _ e => Rec.Fibre.turn_inj a e) ?_ ?_
  · intro v hv
    refine ⟨turn (-a) false v, (turn_mem _ _).mpr hv, ?_⟩
    rw [Rec.Fibre.turn_turn, add_neg_cancel, Rec.Fibre.turn_id]
  intro v _
  have eq : (fun i => (P ∘ turn a false) (v+eu i)) =
      fun i => P (turn a false v + eu (a+i)) := by
    funext i
    rw [Function.comp_apply, Swap.turn_add, Swap.turn_unit]
  rw [eq]
  exact star_rotate (fun i => P (turn a false v + eu i)) a _ _ _ _

private lemma factor_unit (S : Set Plane) (l τ : ℝ) (s : ℕ) (P : Patch) :
    factor S l τ s P ∈ Icc (0:ℝ) 1 := prod_range fun _ _ => star_range ..

-- A single positive placement accounts for all six choices of first spoke.
private lemma gate_value (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000)
    (m : P ∈ placements S x s) (pos : 0 < factor S l τ s P) :
    gateOn S l τ x s = factor S l τ s P := by
  obtain ⟨lo, hi⟩ := factor_unit S l τ s P
  rw [Rec.Fibre.gate_formula hl ht small m pos]
  simp only [factor_turn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [show 6*factor S l τ s P/6 = factor S l τ s P by ring, max_eq_right lo, min_eq_right hi]

-- A moved patch need not vanish outside the ball. Pad it before using
-- the placement sum to exclude a nonzero factor at an inactive gate.
lemma factor_off (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000)
    (root : P 0 = x) (inj : InjOn P ↑(Concrete.ball (4*s+1)))
    (maps : MapsTo P ↑(Concrete.ball (4*s+1)) S) (off : ¬0 < gateOn S l τ x s) :
    factor S l τ s P = 0 := by
  let W := fun v => if v ∈ Concrete.ball (4*s+1) then P v else 0
  have read (v) (hv : v ∈ Concrete.ball (4*s+1)) : W v = P v := ite_eq_left hv
  have m : W ∈ placements S x s := by
    refine ⟨(read _ (zero_mem _)).trans root, ?_, ?_, fun _ hv => ite_eq_right hv⟩
    · intro v hv w hw eq
      rw [read _ hv, read _ hw] at eq
      exact inj hv hw eq
    intro v hv
    rw [read _ hv]
    exact maps hv
  rw [← factor_on read]
  by_contra nz
  have pos := lt_of_le_of_ne (factor_unit S l τ s W).1 (Ne.symm nz)
  exact off (pos.trans_eq (gate_value hl ht small m pos).symm)

lemma factor_on_frame (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000)
    (frame : Frame S l (2^k) P) {T : Plane → Plane} (maps : MapsTo T S D)
    (dist : ∀ x ∈ S, ∀ y ∈ S, ‖(T x-T y)-(x-y)‖ ≤ 1/1000*‖x-y‖)
    (h : ∀ v ∈ Concrete.ball (4*2^k+1), Q v = T (P v)) (root : Q 0 = x)
    (pos : 0 < gateOn D l τ x (2^k)) :
    gateOn D l τ x (2^k) = factor D l τ (2^k) Q ∧
      (lengths Q 0 k).Perm (lengths (chart D l τ x (2^k)) 0 k) := by
  let W := chart D l τ x (2^k)
  obtain ⟨m, on⟩ := Rec.Fibre.chart_of_gate hl ht small pos
  have w : Frame D l (2^k) W := Rec.Fibre.frame_of_factor hl ht small m on.ne'
  have first : T (P 0) = W 0 := (h 0 (zero_mem _)).symm.trans (root.trans m.1.symm)
  obtain ⟨i, agree⟩ := Rec.Fibre.frame_transport hl le_rfl maps dist frame w first
  have eq (v) (hv : v ∈ Concrete.ball (4*2^k+1)) : Q v = (W ∘ turn i false) v :=
    (h v hv).trans (agree v hv)
  constructor
  · rw [factor_on eq, factor_turn]
    exact gate_value hl ht small m on
  have perm := Rec.Fibre.tests_perm (s := 2^k) (X := Q) (Y := W) (z := 0)
    (one_le_pow₀ (by decide)) i (fun v hv => by rw [eq _ (inner_mem hv), Function.comp_apply, add_zero])
  simpa only [W, lengths, zero_add, List.map_map, Function.comp_def] using perm.map frob

end Orient.Swap.Jet.Orbit
