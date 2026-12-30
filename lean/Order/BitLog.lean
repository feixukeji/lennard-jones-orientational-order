import Order.BitLocal
import Order.SeamMasks

/-! The logarithm is taken at each root and scale separately. It is
used on subclouds as a real-valued local function even when an
individual bit there has zero probability. -/
noncomputable section
open LJ LJ.Local Real Set
open scoped Classical
namespace Orient.Swap.End
open Concrete

def bitLog (r : Run) (j : ℕ) (p : Period) (X : Cloud) (x : Plane × Bits) :=
  ∑ k ∈ Finset.range (r.a.topBit j+1), log (r.bit p X x k)

def bitPlane (r : Run) (j : ℕ) (X : Cloud) :=
  ∑ x ∈ X, ∑ k ∈ Finset.range (r.a.topBit j+1),
    log (siteBit r.a (r.spacing (birth r.a k)) k ↑(X.image Prod.fst) x.1 x.2)

lemma bits_log {r : Run} {j : ℕ} {p : Period} {X Z : Cloud} (h : r.bits j p X Z ≠ 0) :
    log (r.bits j p X Z) = ∑ x ∈ Z, bitLog r j p X x := by
  have rows := Finset.prod_ne_zero_iff.mp h
  rw [Run.bits,Real.log_prod rows]
  exact Finset.sum_congr rfl fun x hx => Real.log_prod (Finset.prod_ne_zero_iff.mp (rows x hx))

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}

def bitRange (a : Params) (j : ℕ) :=
  a.τ ≤ 1/1000 ∧ ∀ k ≤ a.topBit j, 40*(2^k:ℕ)*K₀ a ≤ width a j

lemma Context.bit_reach (c : Context a U j p q ν) (scale : bitRange a j)
    {k : ℕ} (hk : k ≤ a.topBit j) :
    let l := (run a U).spacing (birth a k)
    0 < l ∧ 10*(2^k:ℕ)*l ≤ width a j/4 := by
  have h : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  obtain ⟨pos,le⟩ := spacing_range c.valid c.spaced h
  refine ⟨pos,?_⟩
  have g := scale.2 _ hk
  push_cast at g ⊢
  linarith only [g,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^k)]

theorem Context.view_bit (c : Context a U j p q ν) (scale : bitRange a j)
    {b : Period} {x : Plane × Bits} {y : Plane} {X : Cloud} {S : Set Plane}
    (eq : nearView (support b X) S x.1 y (width a j/4)) :
    let r := run a U
    bitLog r j b X x = ∑ k ∈ Finset.range (a.topBit j+1),
      log (siteBit a (r.spacing (birth a k)) k S y x.2) := by
  intro r
  refine Finset.sum_congr rfl fun k m => congrArg log ?_
  have hk : k ≤ a.topBit j := Nat.lt_succ_iff.mp (Finset.mem_range.mp m)
  obtain ⟨pos,d⟩ := c.bit_reach scale hk
  exact bit_local pos c.test.τ.1 scale.1 (x := x.1) (S := support b X)
    (fun z hz => eq z (hz.trans d)) _

end Orient.Swap.End
