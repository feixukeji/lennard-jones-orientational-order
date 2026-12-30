import Orient.Swap.Annulus
import Orient.Swap.Lifts

/-! Quantitative old tests force the displacement bounds in `sewing`. -/
noncomputable section
open Set LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {R : ℕ} {v w : Lattice}

lemma annulus_mem : v ∈ supplied R true false ↔ R ≤ rad v ∧ rad v < 5*R := by
  rw [supplied,Finset.mem_filter,Concrete.square,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico]
  simp only [Bool.true_eq_false,Bool.false_eq_true,false_or,rad]
  omega

lemma annulus_patch (hv : v ∈ supplied R true false) : v ∈ patch R true := by
  obtain ⟨_,_⟩ := annulus_mem.mp hv
  exact in_patch (by omega) (by omega)

private lemma offset_zero {i k u : ℤ} (hR : 4 ≤ R)
    (hi : i.natAbs < 5*R) (hk : k.natAbs < 5*R)
    (h : (k-i+(100*R : ℕ) • u).natAbs ≤ 1) : u = 0 := by
  rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  rcases lt_trichotomy u 0 with l|l|l
  · have a : 100*(R:ℤ)*u ≤ 100*R*(-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  · exact l
  have a : 100*(R:ℤ)*1 ≤ 100*R*u :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  omega

lemma neighbour (hR : 4 ≤ R) (hv : v ∈ supplied R true false)
    (hw : w ∈ supplied R true false) {b : Lattice}
    (h : hex (w-v+(100*R : ℕ) • b) = 1) : ∃ i, w = v+eu i := by
  have i := (annulus_mem.mp hv).2
  have k := (annulus_mem.mp hw).2
  unfold rad at i k
  have a : rad (w-v+(100*R : ℕ) • b) ≤ 1 := (le_max_left _ _).trans h.le
  have e : b = 0 := Prod.ext
    (offset_zero hR (lt_of_le_of_lt (le_max_left _ _) i) (lt_of_le_of_lt (le_max_left _ _) k)
      ((le_max_left _ _).trans a))
    (offset_zero hR (lt_of_le_of_lt (le_max_right _ _) i) (lt_of_le_of_lt (le_max_right _ _) k)
      ((le_max_right _ _).trans a))
  rw [e,smul_zero,add_zero] at h
  suffices w-v = eu 0 ∨ w-v = eu 1 ∨ w-v = eu 2 ∨ w-v = eu 3 ∨ w-v = eu 4 ∨ w-v = eu 5 by
    rcases this with h|h|h|h|h|h <;> exact ⟨_,sub_eq_iff_eq_add'.mp h⟩
  simp [hex,rad] at h
  simp [eu,Prod.ext_iff]
  omega

variable {a : Params} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud} {l : ℕ → ℝ}

lemma regular_witness (h : 0 < old a l j p ν A) :
    ∃ X ∈ completions a j p ν A true,
      regularity a j X (motion (a.R j) (l j) p ν) ≠ 0 := by
  by_contra! e
  have empty : weight a l j p ν A true = 0 := by
    unfold weight
    dsimp only
    refine (congrArg (max (0:ℝ)) ((tsum_congr ?_).trans tsum_zero)).trans (max_self _)
    intro X
    simp only [e _ X.property,zero_mul,mul_zero,↓reduceIte]
  simp [old,empty] at h

def EdgeScale (a : Params) (x : ℝ) :=
  0 < a.C₁*a.lam ∧ 2*(a.C₁*a.lam) ≤ a.C ∧ 0 < a.c₁*a.τ ∧
    2*(a.c₁*a.τ) ≤ min (a.η/4) (x*a.τ/1000)

lemma regular_bounds (hR : 4 ≤ a.R j) {X T : Patch} {x : ℝ}
    (scale : EdgeScale a x) (h : regularity a j X T ≠ 0) :
    (∀ v ∈ supplied (a.R j) true false, ‖(X-T) v‖ ≤ a.C*(a.R j:ℝ)^(1/8:ℝ)) ∧
    (∀ v ∈ supplied (a.R j) true false, ∀ w ∈ supplied (a.R j) true false,
      ∀ b : Lattice, hex (w-v+(100*a.R j : ℕ) • b) = 1 →
        ‖(X-T) v - (X-T) w‖ ≤ min (a.η/4) (x*a.τ/1000)) := by
  simp only [regularity,ne_eq,mul_eq_zero,not_or] at h
  obtain ⟨hp,hc,he,hs⟩ := scale
  constructor
  · intro v hv
    have z := Finset.prod_ne_zero_iff.mp h.1.1.1 v (in_extended (annulus_patch hv))
    have r : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr (by omega)
    exact (cap_support (by positivity) z).trans (by rw [← mul_assoc]; gcongr)
  intro v hv w hw b g
  obtain ⟨i,rfl⟩ := neighbour hR hv hw g
  obtain ⟨lo,hi⟩ := annulus_mem.mp hv
  have z := Finset.prod_ne_zero_iff.mp h.1.1.2 (v,i) (full_faces hR lo hi.le i)
  dsimp only at z
  split at z
  · exact (cap_support he z).trans hs
  next n => exact (n ⟨v,by simp,by omega,by omega⟩).elim

def field (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (X : Patch) : Patch :=
  fun v => if v ∈ supplied (a.R j) true false then
    Real.sqrt a.β • (rotP (angle (a.R j) p ν)).symm ((X-motion (a.R j) l p ν) v) else 0

lemma field_eq {l : ℝ} (hb : 0 < a.β) (X : Patch) (hv : v ∈ supplied (a.R j) true false) :
    physical a j l p ν (field a j l p ν X) v = X v := by
  rw [physical,field,ite_eq_left hv,map_smul,LinearIsometryEquiv.apply_symm_apply,
    inv_smul_smul₀ (Real.sqrt_pos.mpr hb).ne',Pi.sub_apply,add_sub_cancel]

end Orient.Swap
