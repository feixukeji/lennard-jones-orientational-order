import Orient.Evo.Low.Gradient

noncomputable section
open LJ LJ.Local
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M] {u : Field M} {B : ℝ}

def Edges (u : Field M) (B : ℝ) :=
  ∀ x : Lattice, ‖u (red M (x+(1,0))) - u (red M x)‖ ≤ B ∧
    ‖u (red M (x+(0,1))) - u (red M x)‖ ≤ B

lemma edges {a : Params} {U : Correction} {l : ℝ} {j : ℕ} [NeZero (a.M j)]
    {v : Field (a.M j)} (b : 0 < a.b) (β : 0 < a.β)
    (h : convexEnergy a U (a.topBit j) l (a.M j) v ≠ ⊤) :
    Edges v (810 * (a.b * Real.sqrt a.β)) := by
  have hr : 0 < a.R j := Nat.pos_of_ne_zero fun e =>
    NeZero.ne (a.M j) (by simp [Params.M,e])
  intro x
  exact ⟨edge b β h (scale_bound hr) (f := (0,1)) ⟨0,false,by decide⟩ ⟨0,true,by decide⟩ x,
    edge b β h (scale_bound hr) (f := (1,0)) ⟨1,true,by decide⟩ ⟨1,false,by decide⟩ x⟩

lemma walk {e : Lattice} (h : ∀ x, ‖u (red M (x+e)) - u (red M x)‖ ≤ B)
    (x : Lattice) (n : ℤ) :
    ‖u (red M (x+n • e)) - u (red M x)‖ ≤ |(n:ℝ)| * B := by
  have pos (y : Lattice) (k : ℕ) : ‖u (red M (y+k • e)) - u (red M y)‖ ≤ k * B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_smul,one_smul,← add_assoc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ B]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h _) ih)
  rcases Int.eq_nat_or_neg n with ⟨k,rfl|rfl⟩
  · simpa using pos x k
  · rw [norm_sub_rev]
    simpa [sub_eq_add_neg,add_assoc] using pos (x-k • e) k

lemma Edges.delta (h : Edges u B) (x v : Lattice) :
    ‖u (red M (x+v)) - u (red M x)‖ ≤ (|(v.1:ℝ)|+|(v.2:ℝ)|) * B := by
  let y := x+v.2 • ((0,1):Lattice)
  have e : x+v = y+v.1 • ((1,0):Lattice) := by
    apply Prod.ext <;> simp [y]
  rw [e,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (walk (fun z => (h z).1) y v.1) (walk (fun z => (h z).2) x v.2))

lemma coords (v : Lattice) : |(v.1:ℝ)|+|(v.2:ℝ)| ≤ 2 * ‖triPoint 1 v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_triPoint_sq,hexNat_cast]
  rcases le_total 0 (v.1:ℝ) with h|h <;> rcases le_total 0 (v.2:ℝ) with g|g <;>
    simp only [abs_of_nonneg,abs_of_nonpos, *] <;> nlinarith [sq_nonneg ((v.1:ℝ)+v.2)]

lemma Edges.diam (h : Edges u B) (b : 0 ≤ B) (i k : Site M) :
    ‖u i-u k‖ ≤ 2*M*B := by
  have t := h.delta (repIdx k) (repIdx i - repIdx k)
  rw [add_sub_cancel,red_rep,red_rep] at t
  refine t.trans (mul_le_mul_of_nonneg_right ?_ b)
  have d (v w : Fin M) : |(((v.val:ℤ)-w.val:ℤ):ℝ)| ≤ M := by
    push_cast
    rw [abs_le]
    have r : (v.val:ℝ) ≤ M := Nat.cast_le.mpr v.isLt.le
    have s : (w.val:ℝ) ≤ M := Nat.cast_le.mpr w.isLt.le
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) v.val,Nat.cast_nonneg (α := ℝ) w.val]
  rw [two_mul]
  exact add_le_add (d _ _) (d _ _)

def predIdx (i : Site M) : Site M :=
  if i.1.val = 0 then (i.1,⟨i.2.val-1,by omega⟩)
  else (⟨i.1.val-1,by omega⟩,i.2)

lemma pred_reach (i : Site M) : ∃ k : ℕ, predIdx^[k] i = 0 := by
  by_cases e : i = 0
  · exact ⟨0,e⟩
  have d : let y := predIdx i; y.1.val+y.2.val < i.1.val+i.2.val := by
    have t : ¬(i.1.val = 0 ∧ i.2.val = 0) :=
      fun h => e (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    unfold predIdx
    split <;> dsimp only <;> omega
  obtain ⟨k,hk⟩ := pred_reach (predIdx i)
  exact ⟨k+1,by rw [Function.iterate_succ_apply,hk]⟩
termination_by i.1.val+i.2.val

lemma Edges.pred (h : Edges u B) (b : 0 ≤ B) (i : Site M) : ‖u i - u (predIdx i)‖ ≤ B := by
  have d := h (repIdx (predIdx i))
  rw [red_rep] at d
  by_cases e : i.1.val = 0
  · by_cases g : i.2.val = 0
    · have t : predIdx i = i := by apply Prod.ext <;> apply Fin.ext <;> simp [predIdx,e,g]
      simpa [t] using b
    have t : repIdx (predIdx i) + (0,1) = repIdx i := by
      apply Prod.ext <;> simp [repIdx,predIdx,e]
      omega
    rw [t,red_rep] at d
    exact d.2
  have t : repIdx (predIdx i) + (1,0) = repIdx i := by
    apply Prod.ext <;> simp [repIdx,predIdx,e]
    omega
  rw [t,red_rep] at d
  exact d.1

end Orient.Evo.Low
