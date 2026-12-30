import Orient.Swap.Str.Transfer
import Orient.Swap.Loc.Near
import Orient.Rigid.Plane
import Orient.Swap.Str.Smooth

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str.ExchangeMotion
open Concrete

variable {R : ℕ} {v w b : Lattice} {o t : Bool}

lemma inner_labels {t' : Bool} (low : rad v < 2*R) :
    v ∈ supplied R o t ↔ v ∈ supplied R o t' := by
  simp [supplied,show rad v < 5*R by omega]

lemma outer_labels {o' : Bool} (high : 9*R ≤ 2*rad v) :
    v ∈ supplied R o t ↔ v ∈ supplied R o' t := by
  simp [supplied,show R ≤ rad v by omega]

lemma common_label (h : v ∈ Ring R) : v ∈ supplied R o t :=
  in_supplied (annulus_mem.mp h).1 (annulus_mem.mp h).2

private lemma radius (h : v ∈ supplied R o t) : rad v ≤ 50*R := by
  have m := (mem_filter.mp h).1
  rw [Concrete.square,mem_product,mem_Ico,mem_Ico] at m
  unfold rad
  omega

private lemma no_offset {i k u : ℤ} (hr : 4 ≤ R) (small : i.natAbs+k.natAbs ≤ 55*R)
    (edge : (k-i+(100*R : ℕ) • u).natAbs ≤ 1) : u = 0 := by
  rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at edge
  rcases lt_trichotomy u 0 with neg|eq|pos
  · have : 100*(R:ℤ)*u ≤ 100*R*(-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  · exact eq
  have : 100*(R:ℤ)*1 ≤ 100*R*u :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  omega

-- Unless both ends are in the pure outer zone, a unit edge cannot cross
-- the boundary of the fundamental square.
lemma edge_cases (hr : 4 ≤ R) (hv : v ∈ supplied R o t) (hw : w ∈ supplied R o t)
    (edge : hex (w-v+(100*R : ℕ) • b) = 1) :
    (9*R ≤ 2*rad v ∧ 9*R ≤ 2*rad w) ∨ (rad v < 2*R ∧ rad w < 2*R) ∨
      (v ∈ Ring R ∧ w ∈ Ring R ∧ ∃ i, w = v+eu i) := by
  by_cases outer : 9*R ≤ 2*rad v ∧ 9*R ≤ 2*rad w
  · exact Or.inl outer
  have small : rad v + rad w ≤ 55*R := by
    have := radius hv
    have := radius hw
    omega
  have d : rad (w-v+(100*R : ℕ) • b) ≤ 1 := (le_max_left _ _).trans edge.le
  have z : b = 0 := by
    unfold rad at small
    exact Prod.ext
      (no_offset (i := v.1) (k := w.1) hr (by omega) ((le_max_left _ _).trans d))
      (no_offset (i := v.2) (k := w.2) hr (by omega) ((le_max_right _ _).trans d))
  rw [z,smul_zero,add_zero] at edge
  obtain ⟨i,hi⟩ := Rigid.hex_one.mp edge
  have eq := sub_eq_iff_eq_add'.mp hi
  have near := spoke_rad v i
  rw [← eq] at near
  right
  by_cases inner : rad v < 2*R ∧ rad w < 2*R
  · exact Or.inl inner
  exact Or.inr ⟨annulus_mem.mpr (by omega),annulus_mem.mpr (by omega),i,eq⟩

end Orient.Swap.Str.ExchangeMotion
