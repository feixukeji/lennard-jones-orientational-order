import Order.BitLog
import Order.HardLog
import Order.SeamDomain

noncomputable section
open LJ Real Set
open scoped Classical ENNReal
namespace Orient.Swap.End
open Concrete

def bitSum (r : Run) (j : ℕ) (p : Period) (X Z : Cloud) :=
  ∑ x ∈ Z, bitLog r j p X x

def physicalLog (r : Run) (j : ℕ) (p : Period) (X Z : Cloud) :=
  r.smooth j p X + r.chem j p X + hardLog r.a.η p X + bitSum r j p X Z

def prescribedLog (r : Run) (j : ℕ) (p : Period) (ν : Channel) (t : Bool) :=
  if t then 0 else physicalLog r j p ν.2.1 ∅

def charged (r : Run) (j : ℕ) (p : Period) (ν : Channel) (t : Bool) (F : Cloud) :=
  if t then F else r.retained j p ν

variable {r : Run} {p q : Period} {ν : Channel} {j : ℕ} {X : Cloud}

lemma W_log (h : 0 < r.W j p X) : log (r.W j p X) = physicalLog r j p X X := by
  rw [Run.W] at h ⊢
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h.ne'
  rw [log_mul a b,log_mul (exp_pos _).ne' (right_ne_zero_of_mul a),log_exp,
    hard_log (right_ne_zero_of_mul a),bits_log b,physicalLog,bitSum]
  ring

lemma gamma_log (h : 0 < r.gamma j p ν X) :
    let C := ν.2.1
    log (r.gamma j p ν X) = r.chem j p (C ∪ X) - r.chem j p C +
      (hardLog r.a.η p (C ∪ X)-hardLog r.a.η p C) +
      bitSum r j p (C ∪ X) (X ∪ r.retained j p ν) := by
  intro C
  rw [Run.gamma] at h ⊢
  split at h
  next ok =>
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h.ne'
    rw [ite_eq_left ok,log_mul a b,log_mul (exp_pos _).ne' (right_ne_zero_of_mul a),log_exp,
      cross_log ok.2 (right_ne_zero_of_mul a),bits_log b]
    rfl
  exact (lt_irrefl _ h).elim

variable {a : Params} {U : Correction} {e : Seam}

theorem Context.seam_log (c : Context a U j p q ν) (cost : Prices a) (hi : (run a U).Input j)
    (ref : referenceSeam (run a U) j p q ν) (he : e ∈ (run a U).seams j p ν) :
    let r := run a U
    let s := pieces r j p q ν e
    let b := seamPeriod p q e
    let Z := charged r j p ν e.periodic s.F
    Z ⊆ s.F ∧ |unpinned r j p q ν e + physicalLog r j b s.whole (s.base ∪ Z) -
      prescribedLog r j p ν e.periodic| ≤ a.margin j/3 := by
  intro r s b Z
  cases ht : e.periodic with
  | true =>
    obtain ⟨_,_,pos,bound⟩ := ref e he ht
    have whole : s.whole = e.physical := by
      rw [show s.whole = seamCloud ν e from whole_eq c.ref c.angle_eq he,seamCloud,ite_eq_left ht]
    have z : Z = s.F := by simp [Z,charged,ht]
    rw [z,s.base_union,whole,show b = q by simp [b,seamPeriod,ht],prescribedLog,ite_eq_left rfl,sub_zero]
    rw [W_log pos] at bound
    exact ⟨Finset.Subset.refl _,bound⟩
  | false =>
    have pos : 0 < r.gamma j p ν e.physical := by
      have conditions := he.2.2
      simp only [ht,Bool.false_eq_true,↓reduceIte] at conditions
      exact conditions.1
    obtain ⟨base,last⟩ := prescribed_parts c.ref c.angle_eq he ht
    have whole : s.whole = ν.2.1 ∪ e.physical := by
      rw [show s.whole = seamCloud ν e from whole_eq c.ref c.angle_eq he,seamCloud,ite_eq_right (by simp [ht])]
    have z : Z = r.retained j p ν := by simp [Z,charged,ht]
    have e₁ : s.base = e.physical := base
    have e₂ : s.F = ν.2.1 := last
    rw [z,e₁,e₂,whole,show b = p by simp [b,seamPeriod,ht]]
    refine ⟨Finset.filter_subset _ _,?_⟩
    have eq := gamma_log pos
    have empty : bitSum r j p ν.2.1 ∅ = 0 := Finset.sum_empty
    simp only [unpinned,prescribedLog,ht,Bool.false_eq_true,↓reduceIte,eq,physicalLog,empty]
    refine le_trans (le_of_eq (congrArg abs ?_)) (c.local_cost cost hi he ht)
    ring!

end Orient.Swap.End
