import SunHu.DefTorus

/-! The dyadic quarterings in lattice coordinates on the quotient.
All estimates are made on period lifts and hence remain valid across
both seams of the period cell. -/
open LJ Real
noncomputable section
namespace SunHu.Defect

structure Lattice (Γ : AddSubgroup Plane) (M : ℝ) where
  map : ℝ × ℝ →+ Plane
  onto : Function.Surjective map
  lower : ∀ x : ℝ × ℝ, ‖x‖/2 ≤ ‖map x‖
  upper : ∀ x : ℝ × ℝ, ‖map x‖ ≤ 2*‖x‖
  period : ∀ z : Plane, z ∈ Γ ↔ ∃ i j : ℤ, z = map (M*i,M*j)
  mp : 0 < M

namespace Lattice
variable {Γ : AddSubgroup Plane} {M : ℝ}
    (T : Lattice Γ M) {k : ℕ}

def point (a b : ℝ) := T.map (M*a,M*b)

theorem rep (x : Plane ⧸ Γ) :
    ∃ p : ℝ × ℝ, p.1 ∈ Set.Ico (0:ℝ) 1 ∧ p.2 ∈ Set.Ico (0:ℝ) 1 ∧
      (T.point p.1 p.2 : Plane ⧸ Γ) = x := by
  obtain ⟨z,e⟩ : ∃ z : Plane, (z : Plane ⧸ Γ) = x := Quot.exists_rep x
  obtain ⟨⟨a,b⟩,rfl⟩ := T.onto z
  refine ⟨(Int.fract (a/M),Int.fract (b/M)),⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  rw [←e,eq_comm,QuotientAddGroup.eq_iff_sub_mem,T.period]
  refine ⟨⌊a/M⌋,⌊b/M⌋,?_⟩
  have h := T.mp
  rw [point,←map_sub]
  apply congrArg T.map
  ext <;> simp only [Int.fract,Prod.fst_sub,Prod.snd_sub] <;> field_simp <;> ring

def coord (x : Plane ⧸ Γ) := (T.rep x).choose

def index (hk : 0 < k) (p : ℝ) (m : p ∈ Set.Ico (0:ℝ) 1) : Fin k :=
  ⟨⌊k*p⌋₊,(Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) m.1)).mpr
    (by simpa using mul_lt_mul_of_pos_left m.2 (Nat.cast_pos (α:=ℝ) |>.mpr hk))⟩

def bin (hk : 0 < k) (x : Plane ⧸ Γ) : Fin k × Fin k :=
  (index hk (T.coord x).1 (T.rep x).choose_spec.1,
    index hk (T.coord x).2 (T.rep x).choose_spec.2.1)

def center (p : Fin k × Fin k) : Plane ⧸ Γ :=
  (T.map (M/k*p.1.val,M/k*p.2.val) : Plane ⧸ Γ)

theorem close (hk : 0 < k) (x : Plane ⧸ Γ) :
    dist (T.center (T.bin hk x)) x ≤ 2*(M/k) := by
  let q := T.coord x
  have a : (T.point q.1 q.2 : Plane ⧸ Γ) = x := (T.rep x).choose_spec.2.2
  have mp := T.mp
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h (u : ℝ) (p : u ∈ Set.Ico (0:ℝ) 1) :
      |M/k*(index hk u p).val-M*u| ≤ M/k := by
    have d : (↑(index hk u p).val:ℝ) ≤ k*u := Nat.floor_le (mul_nonneg kp.le p.1)
    have e : k*u < (↑(index hk u p).val:ℝ)+1 := Nat.lt_floor_add_one _
    apply abs_le.mpr
    constructor
    · rw [←neg_div,le_sub_iff_add_le,div_mul_eq_mul_div]
      field_simp
      nlinarith
    · rw [div_mul_eq_mul_div]
      field_simp
      nlinarith
  rw [dist_eq_norm]
  conv_lhs => arg 1; arg 2; rw [←a]
  rw [center,point,←QuotientAddGroup.mk_sub]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  rw [←map_sub]
  apply (T.upper _).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h _ (T.rep x).choose_spec.1) (h _ (T.rep x).choose_spec.2.1)



theorem gap_index {i j : Fin k} (ne : i ≠ j) (l : ℤ) :
    1 ≤ |(i.val:ℝ)-j.val + k*l| := by
  have t : (i.val:ℤ)-j.val + k*l ≠ 0 := by
    intro h
    have a := i.isLt
    have c := j.isLt
    rcases lt_trichotomy l 0 with p|rfl|p
    · have z : (k:ℤ)*l ≤ k*(-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · exact ne (Fin.ext (by omega))
    · have z : (k:ℤ)*1 ≤ k*l :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
  exact_mod_cast Int.one_le_abs t

theorem gap (hk : 0 < k) {i j : Fin k × Fin k} (ne : i ≠ j) :
    M/k/2 ≤ dist (T.center i) (T.center j) := by
  have mp := T.mp
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [dist_eq_norm,center,center,←QuotientAddGroup.mk_sub,QuotientAddGroup.le_norm_iff]
  intro z vz
  obtain ⟨a,b,e⟩ := (T.period _).mp (QuotientAddGroup.eq_iff_sub_mem.mp vz)
  rw [←map_sub] at e
  rw [sub_eq_iff_eq_add.mp e,←map_add]
  apply le_trans _ (T.lower _)
  apply div_le_div_of_nonneg_right _ zero_le_two
  rw [Prod.norm_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs]
  have h {x y : Fin k} (g : x ≠ y) (l : ℤ) :
      M/k ≤ |M*l + (M/k*x.val-M/k*y.val)| := by
    have h := mul_le_mul_of_nonneg_left (gap_index g l) (show 0 ≤ M/k by positivity)
    rw [mul_one,←abs_of_pos (show 0 < M/k by positivity),←abs_mul] at h
    rw [show M*l + (M/k*x.val-M/k*y.val) = M/k*(x.val-y.val+k*l) by field_simp; ring]
    simpa only [abs_of_pos (show 0 < M/k by positivity)] using h
  by_cases u : i.1 = j.1
  · exact le_max_of_le_right (h (show i.2 ≠ j.2 from fun t => ne (Prod.ext u t)) b)
  · exact le_max_of_le_left (h u a)

def bins (n e : ℕ) : ℕ := 2^(n-e)
def Cells (n e : ℕ) := Fin (bins n e) × Fin (bins n e)
def cells (n e : ℕ) (x : Plane ⧸ Γ) : Cells n e := T.bin (by unfold bins; positivity) x

theorem side (m n : ℕ) (l : (2:ℝ)^n ≤ 2*M) (h : M ≤ (2:ℝ)^n) :
    M/(bins n m:ℝ) ≤ 2^m ∧ (m ≤ n → (2:ℝ)^m/2 ≤ M/(bins n m:ℝ)) := by
  have e : 0 < (bins n m:ℝ) := by unfold bins; positivity
  constructor
  · rw [div_le_iff₀ e,bins,Nat.cast_pow,Nat.cast_ofNat,←pow_add]
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · intro k
    rw [le_div_iff₀ e,bins,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div,←pow_add,
      Nat.add_sub_of_le k]
    linarith

theorem cell_close {n : ℕ} (l : (2:ℝ)^n ≤ 2*M) (h : M ≤ (2:ℝ)^n)
    (e : ℕ) (x : Plane ⧸ Γ) : dist (T.center (T.cells n e x)) x ≤ 2*2^e :=
  (T.close (k:=bins n e) (by unfold bins; positivity) x).trans
    (mul_le_mul_of_nonneg_left (side e n l h).1 zero_le_two)

theorem cell_gap {n : ℕ} (l : (2:ℝ)^n ≤ 2*M) (h : M ≤ (2:ℝ)^n)
    (e : ℕ) (i j : Cells n e) (ne : i ≠ j) :
    (1/8:ℝ)*2^e < dist (T.center i) (T.center j) := by
  have a : e ≤ n := by
    by_contra! k
    have b : bins n e = 1 := by simp [bins, Nat.sub_eq_zero_of_le k.le]
    have t : Subsingleton (Cells n e) := by rw [Cells,b]; infer_instance
    exact ne (t.elim i j)
  apply lt_of_lt_of_le _ (T.gap (k:=bins n e) (by unfold bins; positivity) ne)
  linarith [(side e n l h).2 a,show 0 < (2:ℝ)^e by positivity]

theorem grid [IsClosed (Γ:Set Plane)] {n : ℕ} (l : (2:ℝ)^n ≤ 2*M) (h : M ≤ (2:ℝ)^n)
    (g : Geometry) (K : Finset (Plane ⧸ Γ)) {Z : ℕ}
    (cap : ((2*(1+g.d+2)+1/8)/(1/8))^2 ≤ Z) : g.Grid K (T.cells n) Z :=
  g.grid_of_centers (quotient_planar Γ) (T.cells n) (fun _ => T.center)
    (by norm_num : 0 ≤ (2:ℝ)) (by norm_num : (0:ℝ)<1/8)
    (T.cell_close l h) (T.cell_gap l h) cap

end Lattice
end SunHu.Defect
