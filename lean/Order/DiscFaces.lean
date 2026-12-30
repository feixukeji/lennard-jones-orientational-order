import Order.DiscRoom
import Order.NodeCount
import Order.RootFace
import Order.DiscStrain

/-! Sum the face errors in all charts on one scale. For a fixed lattice
offset, walking to the chosen vertex bounds its multiplicity by six. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib
open Concrete Rec.Fibre

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {N : ℕ}
    {f : Fans b p y l} (g : MovingFrame f) (I : Finset (Fin b.free))
    (c : ∀ i : ↥I, AtRoot p b y l (8*N) i.val) (d : ∀ i, DiscFrame (c i) f)

include g d in
theorem disc_faces (hl : 0 < l) (small : ∀ i, (f i).tolerance ≤ 1/100)
    {n : ℕ} (pos : 1 ≤ n) (le : n ≤ N) :
    ∑ i : ↥I, Mesh.faceSum n (discField (c i)) strain ≤
      15552*(n:ℝ)^2*∑ j, (f j).tolerance^2 := by
  let Q := ∑ j, (f j).tolerance^2
  have nn : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have bound (v : Lattice) (hv : (hex v:ℝ) ≤ 3/5*(8*N)) :
      (∑ i : ↥I, strain (Mesh.face (discField (c i)) v)) ≤ 144*(6*Q) ∧
      (∑ i : ↥I, strain (Mesh.reverseFace (discField (c i)) v)) ≤ 144*(6*Q) := by
    have val (i : ↥I) := (d i).defect hl small v ((Mesh.point_hex v).trans hv)
    have cost := mul_le_mul_of_nonneg_left (node_count g I c d v hv)
      (by norm_num : (0:ℝ) ≤ 144)
    rw [mul_sum] at cost
    have def' (i : ↥I) : Defect (c i).atIndex l (turn 0 false v)
        (f ((d i).node v)).tolerance := by rw [turn_id]; exact val i
    exact ⟨(sum_le_sum fun i _ => Mesh.strain_low hl (def' i)).trans cost,
      (sum_le_sum fun i _ => Mesh.strain_high hl (def' i)).trans cost⟩
  unfold Mesh.faceSum Mesh.sumFaces
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ Mesh.square (2*n+1), 1728*Q) (sum_le_sum ?_) ?_
  · intro j hj
    obtain ⟨u,v⟩ := Mesh.in_range le (pos.trans le) j hj
    simp only [Mesh.face_window,Mesh.reverse_window,sum_add_distrib]
    exact (add_le_add (bound _ u).1 (bound _ v).2).trans_eq (by ring)
  rw [sum_const,Mesh.card_square,nsmul_eq_mul]
  push_cast
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast pos
  have e : ((2:ℝ)*n+1)^2 ≤ (3*(n:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 1728*Q)).trans_eq
    (by unfold Q; ring)

lemma root_faces (hn : 0 < N) :
    ∑ i : ↥I, ‖Mesh.face (discField (c i)) 0 - (d i).baseOp g.angle‖^2 ≤
      16*spokeError f g.angle := by
  refine (sum_le_sum fun i _ => (d i).root_face g.angle (by positivity)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold spokeError
  change (∑ i ∈ I.attach, (f i.val).frameError (g.angle i.val)) ≤ _
  rw [sum_attach I (fun j => (f j).frameError (g.angle j))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end Orient.Vib
