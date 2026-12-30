import Order.VolumeCompareInitial
import Order.VolumeCompareGrowth

/-! The single comparison for a disc runs over both signs of every
admissible marked tuple, with no restriction on the number of labels. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Compare
open Concrete Thin StrongFlow

structure Test (r : Run) (j : ℕ) (d : Disc) where
  k : ℕ
  x : Args k
  σ : Fin k → Bits
  o : Op k
  ok : admissible r j d x σ o
  sign : ℝ
  unit : |sign| = 1

variable {r : Run} {j : ℕ} {d : Disc} {V : Correction} {B : ℝ}

namespace Test

variable (i : Test r j d)

def w := weight d (i.x i.o.1)

lemma pos : 0 < i.w := (floor_pos d).trans_le (lower (i.ok.1 i.o.1))

def read (V : Correction) := i.sign * difference d V i.x i.σ i.o / i.w

lemma le (h : control r j d V B) : i.read V ≤ B := by
  refine (div_le_iff₀ i.pos).mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, i.unit, one_mul]
  exact h _ _ _ _ i.ok

lemma normalize {K m : ℝ} {W : Correction}
    (h : i.sign * difference d W i.x i.σ i.o ≤
      K * (B * i.w - i.sign * difference d V i.x i.σ i.o) + m * (1+B) * i.w) :
    i.read W ≤ K * (B-i.read V) + m * (1+B) := by
  rw [read, read, div_le_iff₀ i.pos, add_mul, mul_assoc K, sub_mul,
    div_mul_cancel₀ _ i.pos.ne']
  exact h

end Test

lemma of_tests (h : ∀ i : Test r j d, i.read V ≤ B) : control r j d V B := by
  intro k x σ o ok
  have side (sign : ℝ) (u : |sign| = 1) :
      sign * difference d V x σ o ≤ B * weight d (x o.1) := by
    let i : Test r j d := ⟨k,x,σ,o,ok,sign,u⟩
    exact (div_le_iff₀ i.pos).mp (h i)
  have a := side (-1) (by norm_num)
  have b := side 1 (by norm_num)
  rw [neg_one_mul] at a
  rw [one_mul] at b
  exact abs_le.mpr ⟨neg_le.mp a, b⟩

private lemma derivatives (left : strongFlow r j d.p) (right : strongFlow r j d.q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : Test r j d, ∀ t ∈ time,
      HasDerivWithinAt (fun s => i.read (r.flow j s)) (i.read (rateField r j t)) time t ∧
      |i.read (rateField r j t)| ≤ M := by
  obtain ⟨P, hp, dp⟩ := left
  obtain ⟨Q, hq, dq⟩ := right
  have nn : 0 ≤ P+Q := add_nonneg (zero_le_one.trans hp) (zero_le_one.trans hq)
  refine ⟨(P+Q)/floorWeight d, div_nonneg nn (floor_pos d).le, fun i t ht => ?_⟩
  have lp := dp i.k i.x i.σ (Gas.near_sep d.left i.ok.1 i.ok.2.1)
    i.ok.2.2.1 [i.o] (by simp) t ht
  have lq := dq i.k (d.e ∘ i.x) i.σ
    (Gas.near_sep d.right (right_ball i.ok) (right_sep i.ok))
    i.ok.2.2.1 [i.o] (by simp) t ht
  refine ⟨((lp.1.sub lq.1).const_mul i.sign).div_const i.w, ?_⟩
  rw [Test.read, abs_div, abs_of_pos i.pos, abs_mul, i.unit, one_mul]
  exact div_le_div₀ nn ((abs_sub _ _).trans (add_le_add lp.2 lq.2))
    (floor_pos d) (lower (i.ok.1 i.o.1))

theorem evolve (hp : r.a.radius j ≤ d.p.L) (hq : r.a.radius j ≤ d.q.L)
    (strong : ∀ p : Period, r.a.radius j ≤ p.L → strongFlow r j p)
    (source : volumeSource r j) (vb : 0 ≤ r.vol j) (sn : 0 ≤ slope r j)
    (init : control r j d (r.flow j 0) (r.vol j)) :
    ∀ t ∈ time, control r j d (r.flow j t) ((1+r.vol j)*Real.exp (slope r j)-1) := by
  obtain ⟨K, hk, step⟩ := source d hp hq
  obtain ⟨M, hm, der⟩ := derivatives (d := d) (strong d.p hp) (strong d.q hq)
  have bound := growth (f := fun (i : Test r j d) t => i.read (r.flow j t))
    (v := fun i t => i.read (rateField r j t)) vb sn hk hm
    (fun i t ht => (der i t ht).1) (fun i => i.le init) (fun i t ht => (der i t ht).2)
    (fun t ht B bn up i => i.normalize
      (step t ht B bn (of_tests up) i.k i.x i.σ i.o i.ok i.sign i.unit))
  exact fun t ht => of_tests (bound t ht)

end Orient.Evo.Volume.Compare
