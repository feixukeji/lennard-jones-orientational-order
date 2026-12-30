import Orient.Rec.Discrete

/-! Index geometry of (2.6). A placement is determined by its centre and
one spoke as soon as each ordered fan is determined by any one spoke. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

lemma in_ball {v : Lattice} {n : ℕ} : v ∈ ball n ↔ hex v ≤ n := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  rw [Concrete.box,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  unfold hex rad at h
  omega

lemma zero_mem (n : ℕ) : (0 : Lattice) ∈ ball n := in_ball.mpr (Nat.zero_le _)

lemma hex_add (v w : Lattice) : hex (v+w) ≤ hex v + hex w := by
  have bound (v : Lattice) : v.1.natAbs ≤ hex v ∧ v.2.natAbs ≤ hex v ∧
      (v.1+v.2).natAbs ≤ hex v := by unfold hex rad; omega
  have hv := bound v
  have hw := bound w
  change max (max (v.1+w.1).natAbs (v.2+w.2).natAbs) ((v.1+w.1)+(v.2+w.2)).natAbs ≤ _
  simp only [max_le_iff]
  omega

lemma step_mem {v : Lattice} {n : ℕ} (h : v ∈ ball n) (i : Fin 6) :
    v + eu i ∈ ball (n+1) :=
  in_ball.mpr ((hex_add _ _).trans (Nat.add_le_add (in_ball.mp h)
    (Rigid.hex_one.mpr ⟨i,rfl⟩).le))

lemma predecessor {v : Lattice} {n : ℕ} (h : hex v = n+1) :
    ∃ w ∈ ball n, ∃ i, v = w + eu i := by
  have he (w : Lattice) : hd w = hex w := by unfold hex hd rad; omega
  obtain ⟨k,hk⟩ := hd_step ((he v).trans h)
  exact ⟨_,in_ball.mpr ((he _).symm.le.trans hk),k,(sub_add_cancel _ _).symm⟩

lemma hex_zero {v : Lattice} (h : hex v = 0) : v = 0 := by
  unfold hex rad at h
  exact Prod.ext (by change v.1 = 0; omega) (by change v.2 = 0; omega)

lemma eu_inj : Function.Injective eu := by decide

lemma opposite (i : Fin 6) : eu (i+3) = -eu i := by fin_cases i <;> decide

lemma turn_eu (a i : Fin 6) : turn a false (eu i) = eu (a+i) := by
  fin_cases a <;> fin_cases i <;> decide

lemma turn_add (a : Fin 6) (b : Bool) (v w : Lattice) :
    turn a b (v+w) = turn a b v + turn a b w := by
  simp only [turn,Prod.fst_add,Prod.snd_add,add_smul]
  abel

@[simp] lemma turn_zero (a : Fin 6) (b : Bool) : turn a b 0 = 0 := by simp [turn]

lemma turn_turn (a i : Fin 6) (b : Bool) (v : Lattice) :
    turn a false (turn i b v) = turn (a+i) b v := by
  have sm (z : ℤ) (w : Lattice) : turn a false (z • w) = z • turn a false w := by
    simp only [turn,Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,mul_smul]
  conv_lhs => arg 3; unfold turn
  rw [turn_add,sm,sm,turn_eu,turn_eu]
  cases b <;> simp [turn,add_assoc,add_sub_assoc]

lemma turn_id (v : Lattice) : turn 0 false v = v := by
  ext <;> norm_num [turn,eu]

lemma turn_hex (a : Fin 6) (b : Bool) (v : Lattice) : hex (turn a b v) = hex v := by
  fin_cases a <;> cases b <;> norm_num [turn,eu,hex,rad] <;> omega

lemma turn_inj (a : Fin 6) : Function.Injective (turn a false) := by
  intro x y h
  simpa only [turn_turn,neg_add_cancel,turn_id] using congrArg (turn (-a) false) h

lemma turn_mem (a : Fin 6) (b : Bool) {v : Lattice} {n : ℕ} :
    turn a b v ∈ ball n ↔ v ∈ ball n := by rw [in_ball,in_ball,turn_hex]

lemma propagate {X Y : Patch} {n : ℕ} (h₀ : X 0 = Y 0) (h₁ : X (1,0) = Y (1,0))
    (h : ∀ v ∈ ball n, X v = Y v → ∀ i, X (v+eu i) = Y (v+eu i) →
      ∀ k, X (v+eu k) = Y (v+eu k)) :
    ∀ v ∈ ball (n+1), X v = Y v := by
  have star (m : ℕ) (hm : m ≤ n) (v : Lattice) (hv : v ∈ ball m) :
      X v = Y v ∧ ∀ i, X (v+eu i) = Y (v+eu i) := by
    induction m generalizing v with
    | zero =>
      have := hex_zero (Nat.eq_zero_of_le_zero (in_ball.mp hv))
      subst v
      exact ⟨h₀,h 0 (zero_mem n) h₀ 0 (by rw [zero_add]; exact h₁)⟩
    | succ m ih =>
      rcases (in_ball.mp hv).eq_or_lt with e|e
      · obtain ⟨w,hw,i,rfl⟩ := predecessor e
        obtain ⟨t,u⟩ := ih (by omega) w hw
        exact ⟨u i,h _ (in_ball.mpr (e.le.trans hm)) (u i) (i+3)
          (by rw [opposite,add_neg_cancel_right]; exact t)⟩
      exact ih (by omega) v (in_ball.mpr (Nat.le_of_lt_succ e))
  intro v hv
  rcases (in_ball.mp hv).eq_or_lt with e|e
  · obtain ⟨w,hw,i,rfl⟩ := predecessor e
    exact (star n le_rfl w hw).2 i
  exact (star n le_rfl v (in_ball.mpr (Nat.le_of_lt_succ e))).1

end Orient.Rec.Fibre
